import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15158
def cn0 : Cut := ⟨15158,[(66026219018932111,67205258644270184),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5919981710178518),(9518938776799473,10198862975142293),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨16717903689906446,[0, 6, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4589444865566829,[0, 6, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30870379482150948,[0, 9, 6, 7, 10, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨3713122416454873,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16166743583848838,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15158,[(66026219018932111,67205258644270184),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨21806271517539404,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19920084442012822,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨30331238078375708,[0, 9, 6, 2, 7, 10, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15158,[(66026219018932111,67205258644270184),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 5 (10198862975142293) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (10198862975142293) splitn arean0 arean1
end FifthStrict.CloudFourTree15158
