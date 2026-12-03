import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37278
def cn : Cut := ⟨37278,[(61899580330248853,62489100142917890),(208247873825337209,208690013684838987),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6861796982252374,-6727251943384680),(7309185132185309,7479166181771014),(-9149062643003164,-8879972565267777),(2549715743785573,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨4163003480258943,[0, 9, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨998371871512769,[8, 1, 11, 6, 12, 0, 2]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨16626372298280613,[0, 9, 8, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨50269846387875609,[8, 10, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree37278
