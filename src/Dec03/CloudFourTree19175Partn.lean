import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19175
def cn00 : Cut := ⟨19175,[(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,5305678314021330),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨29023811174031224,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11255250023791663,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1091462715815957,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30687070124289090,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨19175,[(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(5305678314021330,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨27033328137038270,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10483353317492903,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1016609072084779,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4941784445846736,[0, 9, 8, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨28582519065465247,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨19175,[(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]⟩
theorem splitn0 : WormCoverage.split cn0.box 2 (5305678314021330) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 2 (5305678314021330) splitn0 arean00 arean01
def cn1 : Cut := ⟨19175,[(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨29023811174031224,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11255250023791663,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1091462715815957,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨30687070124289090,[0, 9, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨19175,[(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(0,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree19175
