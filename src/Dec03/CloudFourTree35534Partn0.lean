import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35534
def cn000 : Cut := ⟨35534,[(56593902016227524,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨34678594359902636,[0, 7, 2, 8, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11126217747259015,[0, 7, 2, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26252781930766283,[0, 7, 2, 8, 10, 1, 3, 5, 6]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn0010 : Cut := ⟨35534,[(56593902016227524,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0010 : AnnotatedLeaf := [⟨⟨34678594359902636,[0, 7, 2, 8, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11126217747259015,[0, 7, 2, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26252781930766283,[0, 7, 2, 8, 10, 1, 3, 5, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 6 true) .terminal .terminal))⟩]
def tn0010 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)))
theorem checkn0010 : CornerKernel.rawCheck fn0010 tn0010 cn0010.box = true := by decide +kernel
theorem arean0010 : StrictCut cn0010 := physical cn0010 fn0010 tn0010 checkn0010
def cn0011 : Cut := ⟨35534,[(56593902016227524,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn0011 : AnnotatedLeaf := [⟨⟨34678594359902636,[0, 7, 2, 8, 1, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11126217747259015,[0, 7, 2, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26252781930766283,[0, 7, 2, 8, 10, 1, 3, 5, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 6 true) .terminal .terminal))⟩]
def tn0011 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
theorem checkn0011 : CornerKernel.rawCheck fn0011 tn0011 cn0011.box = true := by decide +kernel
theorem arean0011 : StrictCut cn0011 := physical cn0011 fn0011 tn0011 checkn0011
def cn001 : Cut := ⟨35534,[(56593902016227524,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn001 : WormCoverage.split cn001.box 7 (2719696793371278) = some (cn0010.box,cn0011.box) := by decide +kernel
theorem arean001 : StrictCut cn001 :=
  CloudFourSplit.join cn001 cn0010 cn0011 7 (2719696793371278) splitn001 arean0010 arean0011
def cn00 : Cut := ⟨35534,[(56593902016227524,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (2719696793371278) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (2719696793371278) splitn00 arean000 arean001
def cn01 : Cut := ⟨35534,[(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨4443627024157824,[0, 2, 10, 1, 3, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1278987633191500,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨2428530139891584,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10628348688934936,[0, 2, 1, 3, 6, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9622305061565403,[0, 7, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨735580132162246,[0, 7, 8, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20700708116531020,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨22219507241493418,[0, 7, 8, 1, 5, 6]⟩,.terminal⟩]
def tn01 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done .done) (.branch (2,1) .done .done)))) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35534,[(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 0 (66026219018932111) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 0 (66026219018932111) splitn0 arean00 arean01
end FifthStrict.CloudFourTree35534
