import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15591
def cn : Cut := ⟨15591,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨195183522912634,[4, 9, 8, 1, 11]⟩,.terminal⟩,⟨⟨9346063484248969,[4, 7, 8, 1, 11]⟩,.terminal⟩,⟨⟨23948372741924630,[8, 2, 10, 1, 6, 4, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38567974288841701,[8, 2, 10, 1, 11, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) .done .done)))) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree15591
