import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree02904
def cn0 : Cut := ⟨2904,[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨3525982071324535,[0, 6, 2, 7, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6896407505676684,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6243770995778471,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8019510713179508,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2454912156879657,[0, 9, 6, 2, 7, 10, 3, 1, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 2 6 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29602948804900233,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15314061790188845,[0, 9, 6, 2, 7, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) (.branch (1,0) (.branch (1,3) .done .done) .done)))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨2904,[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3525982071324535,[0, 6, 2, 7, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6896407505676684,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6243770995778471,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8019510713179508,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2454912156879657,[0, 9, 6, 2, 7, 10, 3, 1, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29602948804900233,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15314061790188845,[0, 9, 6, 2, 7, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,0) .done .done)) (.branch (1,0) (.branch (0,3) .done (.branch (2,2) (.branch (0,0) .done .done) .done)) (.branch (2,3) .done .done))))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨2904,[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(0,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree02904
