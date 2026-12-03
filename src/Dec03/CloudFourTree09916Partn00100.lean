import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree09916
def cn00100 : Cut := ⟨9916,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-17221764975064777,-13992684042240132),(-5439393586742557,0),(-17221764975064777,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def fn00100 : AnnotatedLeaf := [⟨⟨45323910435965440,[0, 2, 10, 1]⟩,.terminal⟩,⟨⟨2830472510111232,[0, 2, 1, 11, 12]⟩,.terminal⟩,⟨⟨23903211091851264,[0, 2, 7, 1, 11]⟩,.terminal⟩]
def tn00100 : CornerProof.Search := .done
theorem checkn00100 : CornerKernel.rawCheck fn00100 tn00100 cn00100.box = true := by decide +kernel
theorem arean00100 : StrictCut cn00100 := physical cn00100 fn00100 tn00100 checkn00100
end FifthStrict.CloudFourTree09916
