import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20810
def cn : Cut := ⟨20810,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨45517711792043788,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26539882245884147,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree20810
