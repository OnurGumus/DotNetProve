// FsLiveDocs filters the rows. Reveal matches inside collapsed sections, then
// restore the reader's open sections when they clear the filter.
window.addEventListener('DOMContentLoaded', () => {
  const filter = document.getElementById('sidebar-filter');
  if (!filter) return;
  const folders = document.querySelectorAll('#sidebar-root details');
  let previous;
  filter.addEventListener('input', () => {
    if (!filter.value.trim()) {
      previous?.forEach((open, folder) => { folder.open = open; });
      previous = undefined;
      return;
    }
    previous ??= new Map(Array.from(folders, folder => [folder, folder.open]));
    for (const folder of folders) {
      folder.open = folder.parentElement.style.display !== 'none';
    }
  });
});
