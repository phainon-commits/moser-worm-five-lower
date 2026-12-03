import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree26167
def cn0 : Cut := ⟨26167,[(16506554754733027,18864634005409174),(0,14148475504056880),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨19087552473661626,[8, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31453663007745853,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21516378556520455,[2, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨26167,[(16506554754733027,18864634005409174),(0,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨27213494852151391,[8, 9, 2, 1, 11, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44844099185776544,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨26167,[(16506554754733027,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree26167
