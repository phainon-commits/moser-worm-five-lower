import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree06222
def cn : Cut := ⟨6222,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def fn : AnnotatedLeaf := [⟨⟨51417768301494133,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20639825736433802,[5, 0, 9, 2, 1, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree06222
