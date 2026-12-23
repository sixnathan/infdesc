// A page open across a deploy asks for chunks the new deploy no longer has: reload once to get the
// new page (sessionStorage stops a loop if the chunk is missing for another reason).
export function reloadForNewVersion(e) {
	if (sessionStorage.getItem('infdesc:reloaded')) throw e;
	sessionStorage.setItem('infdesc:reloaded', '1');
	location.reload();
	return new Promise(() => {});
}
addEventListener('load', () => setTimeout(() => sessionStorage.removeItem('infdesc:reloaded'), 10_000));
