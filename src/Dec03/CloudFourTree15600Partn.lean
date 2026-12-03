import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15600
def cn : Cut := ⟨15600,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-12136504919405081,-10763603109415486),(-16658142859399081,-16318180760227671),(-16145404664123229,-15069044353181680),(-5270401955476987,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def fn : AnnotatedLeaf := [⟨⟨195183522912634,[4, 9, 8, 1, 11]⟩,.terminal⟩,⟨⟨9346063484248969,[4, 7, 8, 1, 11]⟩,.terminal⟩,⟨⟨23948372741924630,[8, 2, 10, 1, 6, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38567974288841701,[8, 2, 10, 1, 11, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree15600
