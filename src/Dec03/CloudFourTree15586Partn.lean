import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15586
def cn : Cut := ⟨15586,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15857719043382444,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-342672050175187)]⟩
def fn : AnnotatedLeaf := [⟨⟨38876510902424125,[0, 7, 8, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19389528923107260,[8, 2, 5, 10, 1, 12, 0, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13791554212396550,[4, 7, 8, 5, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree15586
