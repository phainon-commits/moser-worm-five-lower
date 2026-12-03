import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28872
def cn000 : Cut := ⟨28872,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10931589176956256),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨3243439480398427,[4, 0, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5360871647324545,[4, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5456671823565449,[4, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨24260534395010299,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨10801210961579732,[5, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22934865730049480,[4, 0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨28872,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10931589176956256),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨3025357183970181,[4, 0, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5000417503884818,[4, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4845006567212166,[4, 9, 5, 6, 1, 11]⟩,(.cut 1 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5089776270455799,[4, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨22629305236761796,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨10074959429851479,[5, 6, 10, 1, 4, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21392771845791694,[4, 0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨28872,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10931589176956256),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (-23117422743655867) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (-23117422743655867) splitn00 arean000 arean001
def cn01 : Cut := ⟨28872,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10931589176956256),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨3025357183970181,[4, 0, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5000417503884818,[4, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4845006567212166,[4, 9, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5089776270455799,[4, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨22629305236761796,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨10074959429851479,[5, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21392771845791694,[4, 0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨28872,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10931589176956256),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (3537118876014220) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (3537118876014220) splitn0 arean00 arean01
def cn1 : Cut := ⟨28872,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-10931589176956256,-8946854622613929),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3243439480398427,[4, 0, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5360871647324545,[4, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5456671823565449,[4, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨24260534395010299,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨10801210961579732,[5, 6, 10, 1, 4, 8]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22934865730049480,[4, 0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨28872,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8946854622613929),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-10931589176956256) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-10931589176956256) splitn arean0 arean1
end FifthStrict.CloudFourTree28872
