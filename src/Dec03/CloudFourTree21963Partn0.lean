import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21963
def cn0000 : Cut := ⟨21963,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0000 : AnnotatedLeaf := [⟨⟨38893614852366277,[0, 8, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33163979185561658,[0, 8, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩]
def tn0000 : CornerProof.Search := .done
theorem checkn0000 : CornerKernel.rawCheck fn0000 tn0000 cn0000.box = true := by decide +kernel
theorem arean0000 : StrictCut cn0000 := physical cn0000 fn0000 tn0000 checkn0000
def cn00010 : Cut := ⟨21963,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn00010 : AnnotatedLeaf := [⟨⟨744896602601282,[0, 9, 5, 10, 1, 3, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10872819064443696,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34259123003512326,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26180755367370630,[0, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn00010 : CornerProof.Search := .done
theorem checkn00010 : CornerKernel.rawCheck fn00010 tn00010 cn00010.box = true := by decide +kernel
theorem arean00010 : StrictCut cn00010 := physical cn00010 fn00010 tn00010 checkn00010
def cn00011 : Cut := ⟨21963,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn00011 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩]
def tn00011 : CornerProof.Search := .done
theorem checkn00011 : CornerKernel.rawCheck fn00011 tn00011 cn00011.box = true := by decide +kernel
theorem arean00011 : StrictCut cn00011 := physical cn00011 fn00011 tn00011 checkn00011
def cn0001 : Cut := ⟨21963,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0001 : WormCoverage.split cn0001.box 7 (2719696793371278) = some (cn00010.box,cn00011.box) := by decide +kernel
theorem arean0001 : StrictCut cn0001 :=
  CloudFourSplit.join cn0001 cn00010 cn00011 7 (2719696793371278) splitn0001 arean00010 arean00011
def cn000 : Cut := ⟨21963,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn000 : WormCoverage.split cn000.box 3 (2719696793371278) = some (cn0000.box,cn0001.box) := by decide +kernel
theorem arean000 : StrictCut cn000 :=
  CloudFourSplit.join cn000 cn0000 cn0001 3 (2719696793371278) splitn000 arean0000 arean0001
def cn001 : Cut := ⟨21963,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨38893614852366277,[0, 8, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33163979185561658,[0, 8, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩]
def tn001 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done .done)))) .done)
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨21963,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 5 (-2719696793371279) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 5 (-2719696793371279) splitn00 arean000 arean001
def cn01 : Cut := ⟨21963,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨37014388215178995,[0, 5, 1, 3, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2172973415320799,[0, 2, 1, 7, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1029511344572337,[0, 5, 1, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31840721062855802,[0, 2, 10, 1, 3, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨21963,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 0 (66026219018932111) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 0 (66026219018932111) splitn0 arean00 arean01
end FifthStrict.CloudFourTree21963
