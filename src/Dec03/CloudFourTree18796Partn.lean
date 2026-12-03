import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18796
def cn0 : Cut := ⟨18796,[(9432317002704587,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16739146268628828),(-19037877553598949,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨24681045815197013,[4, 12, 9, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4429650262837325,[8, 9, 1, 11, 7]⟩,.terminal⟩,⟨⟨11112807539741582,[8, 9, 10, 1, 7]⟩,.terminal⟩,⟨⟨31834090420152014,[9, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨18796,[(9432317002704587,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16739146268628828),(-19037877553598949,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨18243352074992681,[4, 12, 9, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3274240075526561,[8, 9, 1, 11, 7]⟩,.terminal⟩,⟨⟨8214192461986668,[8, 9, 10, 1, 7]⟩,.terminal⟩,⟨⟨23530628477841469,[9, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18795180947580555,[9, 0, 10, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨18796,[(9432317002704587,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(12916323731298582,16739146268628828),(-19037877553598949,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 6 (12916323731298582) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (12916323731298582) splitn arean0 arean1
end FifthStrict.CloudFourTree18796
