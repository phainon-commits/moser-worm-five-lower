import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28903
def cn : Cut := ⟨28903,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(14148475504056880,17685594380071100),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨22414144249104323,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22579853792447723,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15145527641421766,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11918068354954122,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree28903
