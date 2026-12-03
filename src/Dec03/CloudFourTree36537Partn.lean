import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36537
def cn0 : Cut := ⟨36537,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨38204324941746176,[1, 11, 6, 12, 0, 7, 8]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2529843066683648,[2, 3, 1, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5870591172604160,[6, 0, 7, 2, 8, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨259672472648960,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨14487134421010944,[2, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8811026303994368,[6, 12, 0, 2, 8, 3, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1895001659239680,[7, 8, 10, 1, 11, 6, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨36537,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,3) (.branch (0,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)) .done) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨36537,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree36537
