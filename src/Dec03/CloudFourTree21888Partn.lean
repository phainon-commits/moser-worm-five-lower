import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21888
def cn0 : Cut := ⟨21888,[(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨25301040858501135,[4, 11, 2, 6, 12, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨2455067371392282,[4, 11, 2, 6, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨44301485808034517,[8, 11, 2, 6, 12, 1, 9, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21888,[(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26609723690403989,[2, 6, 12, 1, 9, 4, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨45447870347523946,[8, 0, 6, 12, 1, 9, 7]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (2,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21888,[(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree21888
