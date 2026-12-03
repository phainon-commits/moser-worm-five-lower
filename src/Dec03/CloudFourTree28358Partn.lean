import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28358
def cn : Cut := ⟨28358,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-5439393586742557),(-12916323731298583,-5975473263347125),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨45287281150211182,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26770312887716753,[9, 2, 1, 8, 5, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree28358
