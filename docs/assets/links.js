// The one place for every external link of the website. Leave a value empty while it is not public:
// every element that uses it (marked data-link="key" in the pages) then shows a muted "in preparation"
// label instead of a dead link. Fill a value in and every link to it on every page becomes live, with no
// other edit. Relative or absolute URLs are both fine.
window.MWSS_LINKS = {
  paper: "",          // the paper: e.g. "https://arxiv.org/abs/XXXX.XXXXX". Empty: "Paper: in preparation".
  si: "",             // the Supplementary Information (PDF or arXiv ancillary file). Empty: "in preparation".
  arxivId: "",        // e.g. "2612.01234": added to the BibTeX entry when set.
  year: "",           // year of the paper, for the BibTeX entry, e.g. "2027".
  repository: "https://github.com/fabiofurini/mwss-claw-free",     // e.g. "https://github.com/fabiofurini/mwss-claw-free" (when the repository is public).
  lean: "https://github.com/fabiofurini/mwss-claw-free/tree/main/lean",           // e.g. "https://github.com/fabiofurini/mwss-claw-free/tree/main/lean".
  formalization: "https://github.com/fabiofurini/mwss-claw-free/blob/main/FORMALIZATION.md"   // e.g. "https://github.com/fabiofurini/mwss-claw-free/blob/main/FORMALIZATION.md".
};
