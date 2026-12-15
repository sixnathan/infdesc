-- `#shape name` prints, as JSON, what a theorem's info page shows: its variables, its hypotheses, its
-- conclusion, example types for a general type, and which ways of using it work (rw, exact). It is
-- pasted after the imports of the files that tools/extract.mjs runs for the theorems' signatures.
open Lean Meta Elab Command Term in
elab "#shape " n:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let info ← getConstInfo name
  -- Name the unnamed hypotheses h₁, h₂, …
  let rec fresh (e : Expr) (k : Nat) : Expr := match e with
    | .forallE nm d b bi =>
      if nm.hasMacroScopes || nm.isAnonymous || (nm.toString.splitOn "✝").length > 1 then
        .forallE (.mkSimple s!"h{k.toSubscriptString}") d (fresh b (if bi.isInstImplicit then k else k + 1)) bi
      else .forallE nm d (fresh b k) bi
    | e => e
  -- Types that the theorem can be used at, when it is about any type with some structure.
  let mut types : Array String := #[]
  for (c, s) in [(``Nat, "ℕ"), (``Int, "ℤ"), (`Real, "ℝ")] do
    if (← getEnv).contains c then
      let saved ← saveState
      try
        let mut ty ← inferType (← mkConstWithFreshMVarLevels name)
        let mut general := false
        while ty.isForall do
          let d := ty.bindingDomain!
          if d.isSort && !d.isProp then ty := ty.bindingBody!.instantiate1 (mkConst c)
          else if ty.bindingInfo!.isInstImplicit then
            general := true
            ty := ty.bindingBody!.instantiate1 (← synthInstance d)
          else ty := ty.bindingBody!.instantiate1 (← mkFreshExprMVar d)
        if general then types := types.push s
      catch _ => pure ()
      saved.restore
  withOptions (fun o => (o.set `pp.universes false).set `format.width (100000 : Nat)) do
  forallTelescope (fresh info.type 1) fun xs concl => do
    let mut vars := #[]
    let mut hyps := #[]
    let mut typeVars := #[]
    let mut args := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let entry := Json.mkObj [("name", d.userName.toString), ("type", toString (← ppExpr d.type))]
      if d.binderInfo.isInstImplicit || (← isClass? d.type).isSome then pure ()
      else if ← isProp d.type then hyps := hyps.push entry
      else if d.type.isSort && !d.type.isProp then typeVars := typeVars.push d.userName.toString
      else vars := vars.push entry
      if d.binderInfo.isExplicit then args := args.push d.userName.toString
    let pp := fun (e : Expr) => do return toString (← ppExpr e)
    let (kind, l, r) ← match concl.eq?, concl.iff? with
      | some (_, a, b), _ => pure ("eq", ← pp a, ← pp b)
      | _, some (a, b) => pure ("iff", ← pp a, ← pp b)
      | _, _ => pure ("prop", "", "")
    let call := " ".intercalate (n.getId.toString :: args.toList)
    let works := fun (s : String) => do
      let saved ← saveState
      let ok ← try
        match Parser.runParserCategory (← getEnv) `tactic s with
        | .error _ => pure false
        | .ok stx =>
          let g ← mkFreshExprMVar concl
          let (gs, _) ← Lean.Elab.runTactic g.mvarId! stx
          pure (gs.isEmpty && !(← Core.getMessageLog).hasErrors)
        catch _ => pure false
      saved.restore
      return ok
    let rw ← if kind == "prop" then pure false else works s!"rw [{call}]"
    let exact ← works s!"exact {call}"
    -- As a fact: every implicit argument must be clear from the explicit ones.
    let fact ← works s!"(have fact := {call}; exact fact)"
    -- Backwards: `apply` must leave just the hypotheses, which `assumption` then finds here.
    let apply ← works s!"(apply {n.getId} <;> assumption)"
    let back ← if kind == "prop" then pure false else works s!"rw [← {call}]"
    logInfo m!"{(Json.mkObj [("vars", toJson vars), ("hyps", toJson hyps), ("typeVars", toJson typeVars), ("types", toJson types), ("concl", ← pp concl), ("kind", kind), ("lhs", l), ("rhs", r), ("call", call), ("rw", rw), ("back", back), ("exact", exact), ("fact", fact), ("apply", apply)]).compress}"
