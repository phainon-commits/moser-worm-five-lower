import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree26154
def cn : Cut := ⟨26154,[(70742377520284405,75458536021636699),(21222713256085320,24759832132099540),(0,14148475504056880),(-21757574346970227,-13598483966856393),(-12916323731298583,-8610882487532389),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨5538142214332030,[4, 5, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10887919868717659,[4, 5, 6, 10, 1]⟩,.terminal⟩,⟨⟨55631531954878246,[5, 2, 6, 1, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done)))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree26154
