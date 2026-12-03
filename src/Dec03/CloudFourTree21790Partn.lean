import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21790
def cn0 : Cut := ⟨21790,[(64847179393594037,66026219018932111),(313035020527258482,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-11839963420357035,-10883150260804110),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨31669155133826354,[0, 9, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25386244038233550,[0, 9, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨15002194865868030,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21790,[(64847179393594037,66026219018932111),(313035020527258482,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-10883150260804110,-9926337101251185),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨31669155133826354,[0, 9, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25386244038233550,[0, 9, 2, 7, 1, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨15002194865868030,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21790,[(64847179393594037,66026219018932111),(313035020527258482,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-11839963420357035,-9926337101251185),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-10883150260804110) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-10883150260804110) splitn arean0 arean1
end FifthStrict.CloudFourTree21790
