import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30454
def cn : Cut := ⟨30454,[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17024732851655288,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def fn : AnnotatedLeaf := [⟨⟨16882927716989629,[4, 9, 5, 6, 1]⟩,.terminal⟩,⟨⟨33938418285353820,[4, 5, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9812912597001243,[4, 9, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11423335438583242,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree30454
