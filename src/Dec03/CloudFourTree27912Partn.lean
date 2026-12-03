import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27912
def cn0 : Cut := ⟨27912,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨1012692598750238,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21556937614476584,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12714330154309206,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11339623085416178,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25434010584975728,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨27912,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨1012692598750238,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨21556937614476584,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨12714330154309206,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨11339623085416178,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25434010584975728,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨27912,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742),(2719696793371278,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 5 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree27912
