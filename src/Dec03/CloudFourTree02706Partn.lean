import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree02706
def cn0 : Cut := ⟨2706,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-1359848396685640),(-4305441243766195,-2166440748075889)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨2154718923080956,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15479515465644747,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16393841954543434,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨7089279239779205,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29281263168700622,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1658975286178969,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨2706,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-1359848396685640),(-2166440748075889,-27440252385583)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2154718923080956,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15479515465644747,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16393841954543434,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨7089279239779205,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29281263168700622,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1658975286178969,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨2706,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-5439393586742557,-1359848396685640),(-4305441243766195,-27440252385583)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-2166440748075889) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-2166440748075889) splitn arean0 arean1
end FifthStrict.CloudFourTree02706
