import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree09190
def cn0 : Cut := ⟨9190,[(0,9432317002704587),(120262041784483484,123799160660497704),(0,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-19600889836839103,-15239838505162109),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,8610882487532388)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨9190,[(0,9432317002704587),(120262041784483484,123799160660497704),(0,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-15239838505162109,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,8610882487532388)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨8663429240519061,[0, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11970119165289175,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6188577891624873,[9, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45235467740494825,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨9190,[(0,9432317002704587),(120262041784483484,123799160660497704),(0,14148475504056880),(-19037877553598949,-16318180760227671),(11839963420357033,12916323731298582),(-19600889836839103,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-15239838505162109) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-15239838505162109) splitn arean0 arean1
end FifthStrict.CloudFourTree09190
