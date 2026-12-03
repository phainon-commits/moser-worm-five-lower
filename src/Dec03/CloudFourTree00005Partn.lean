import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree00005
def cn : Cut := ⟨5,[(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1376385794661328,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,13845245557927246),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨72057594037927936,[7, 0, 8, 10, 1, 6]⟩,.terminal⟩]
def tn : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree00005
