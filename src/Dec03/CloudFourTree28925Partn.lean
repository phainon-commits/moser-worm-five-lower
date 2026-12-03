import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28925
def cn00 : Cut := ⟨28925,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨11826796696486453,[0, 2, 10, 11, 7]⟩,.terminal⟩,⟨⟨2101472036024224,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11374633348343416,[0, 9, 8, 2, 10, 1, 3, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19301326818757858,[0, 9, 8, 2, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17738712711933929,[0, 9, 2, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9315303475616334,[5, 10, 11, 4, 12, 0, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨399348950765719,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨28925,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨11892707030264743,[0, 2, 10, 11, 7]⟩,.terminal⟩,⟨⟨2113183467857769,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11438023791236351,[0, 9, 8, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19408892453446253,[0, 9, 8, 2, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17837569951611355,[0, 9, 2, 1, 3, 4, 7, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9367217343511462,[5, 10, 11, 4, 12, 0, 8]⟩,(.rotate 1 .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨28925,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (-6458161865649292) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (-6458161865649292) splitn0 arean00 arean01
def cn10 : Cut := ⟨28925,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨11826796696486453,[0, 2, 10, 11, 7]⟩,.terminal⟩,⟨⟨2101472036024224,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11374633348343416,[0, 9, 8, 2, 10, 1, 3, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19301326818757858,[0, 9, 8, 2, 1, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17738712711933929,[0, 9, 2, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9315303475616334,[5, 10, 11, 4, 12, 0, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨399348950765719,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨28925,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨11892707030264743,[0, 2, 10, 11, 7]⟩,.terminal⟩,⟨⟨2113183467857769,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11438023791236351,[0, 9, 8, 2, 10, 1, 3, 4, 7]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19408892453446253,[0, 9, 8, 2, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17837569951611355,[0, 9, 2, 1, 3, 4, 7, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9367217343511462,[5, 10, 11, 4, 12, 0, 8]⟩,(.rotate 1 .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨28925,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-6458161865649292) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-6458161865649292) splitn1 arean10 arean11
def cn : Cut := ⟨28925,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree28925
