import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20583
def cn : Cut := ⟨20583,[(66026219018932111,75458536021636699),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-14793315249019608,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 2, 10, 1, 11, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree20583
