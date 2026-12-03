import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree08717
def cn : Cut := ⟨8717,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[8, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree08717
