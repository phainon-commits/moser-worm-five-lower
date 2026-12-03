import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree33698
def cn : Cut := ⟨33698,[(70742377520284405,75458536021636699),(346637649849393573,367860363105478894),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨20321984924039948,[0, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10224556659784647,[4, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12564533736122066,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28946518717981272,[4, 6, 2, 10, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree33698
