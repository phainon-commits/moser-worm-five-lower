import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22923
def cn00 : Cut := ⟨22923,[(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨22923,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8589246474346561,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨27627736051789460,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26616743092542836,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7059151569794105,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4718548837803417,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2458630231232166,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2010965415954020,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1565818838811932,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨22923,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨24519614426959707,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21821967623349560,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12755527010088818,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9184553503356314,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3520547485711498,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨255383988462039,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨22923,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 4 (-3767261088295421) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 4 (-3767261088295421) splitn01 arean010 arean011
def cn0 : Cut := ⟨22923,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 0 (57772941641565597) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 0 (57772941641565597) splitn0 arean00 arean01
def cn10 : Cut := ⟨22923,[(56593902016227524,57772941641565597),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨22923,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8589246474346561,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨21625872169626978,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17216312202030474,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15355144456197704,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7339601033755181,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6580689111368341,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3939975064949258,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨22923,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨42562942508858625,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10696470953224820,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7281288515268485,[0, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5858584781134885,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3272686102711393,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2385621176729728,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨22923,[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 4 (-3767261088295421) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 4 (-3767261088295421) splitn11 arean110 arean111
def cn1 : Cut := ⟨22923,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 0 (57772941641565597) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 0 (57772941641565597) splitn1 arean10 arean11
def cn : Cut := ⟨22923,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8589246474346561,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree22923
