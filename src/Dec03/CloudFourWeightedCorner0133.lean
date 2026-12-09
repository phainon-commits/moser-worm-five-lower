import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0133
def c30757 : Cut := ⟨30757,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,0),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30757 : AnnotatedLeaf := [⟨⟨17252032118922061,[4, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10465944645602257,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨29264487872578216,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15075129400825400,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t30757 : CornerProof.Search := (.branch (1,0) .done .done)
def c30760 : Cut := ⟨30760,[(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(5305678314021330,10611356628042660),(-679924198342820,0),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(10763603109415485,11301783264886259),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f30760 : AnnotatedLeaf := [⟨⟨30923604535756688,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21476840122326280,[4, 12, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18110469224675457,[0, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1546680155169510,[4, 12, 0, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t30760 : CornerProof.Search := (.branch (1,0) .done .done)
def c30763 : Cut := ⟨30763,[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,10611356628042660),(-1359848396685640,-679924198342820),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30763 : AnnotatedLeaf := [⟨⟨30923604535756688,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21476840122326280,[4, 12, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18110469224675457,[0, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1546680155169510,[4, 12, 0, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t30763 : CornerProof.Search := (.branch (0,1) .done .done)
def c30826 : Cut := ⟨30826,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]⟩
def f30826 : AnnotatedLeaf := [⟨⟨28176573026198518,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10997216340305022,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18718001192810034,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14165803478614360,[4, 12, 0, 9, 8, 5, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t30826 : CornerProof.Search := (.branch (2,1) .done .done)
def c30900 : Cut := ⟨30900,[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,7074237752028440),(16318180760227669,21757574346970226),(-11162451259902642,-4305441243766195),(13598483966856391,14958332363542030),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f30900 : AnnotatedLeaf := [⟨⟨36751404082052584,[8, 10, 11, 6, 0]⟩,.terminal⟩,⟨⟨3480342228932450,[0, 9, 7, 8, 10, 11, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8506383259115509,[0, 8, 10, 11, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23319464467827392,[0, 8, 10, 11, 1, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t30900 : CornerProof.Search := (.branch (1,3) .done .done)
def c31010 : Cut := ⟨31010,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-7479166181771017,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31010 : AnnotatedLeaf := [⟨⟨9061858902986432,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3967667236488140,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29560766649638400,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29467301248814962,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31010 : CornerProof.Search := (.branch (0,3) .done .done)
def c31092 : Cut := ⟨31092,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]⟩
def f31092 : AnnotatedLeaf := [⟨⟨7023691120649190,[2, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31354001230295905,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12939835475714812,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20740066211268027,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31092 : CornerProof.Search := (.branch (2,3) .done .done)
def c31135 : Cut := ⟨31135,[(56593902016227524,61310060517579817),(328952055469322472,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-19037877553598949,-13598483966856393),(-2152720621883098,0),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f31135 : AnnotatedLeaf := [⟨⟨32611419721027833,[9, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22428037040942294,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨603858130420554,[9, 0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16414279145537253,[9, 0, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t31135 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c30757,c30760,c30763,c30826,c30900,c31010,c31092,c31135]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30757,t30757,c30757.box),(f30760,t30760,c30760.box),(f30763,t30763,c30763.box),(f30826,t30826,c30826.box),(f30900,t30900,c30900.box),(f31010,t31010,c31010.box),(f31092,t31092,c31092.box),(f31135,t31135,c31135.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30757 : FifthStrict.CornerKernel.rawCheck f30757 t30757 c30757.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30757 : StrictCut c30757 := physical c30757 f30757 t30757 check30757
theorem check30760 : FifthStrict.CornerKernel.rawCheck f30760 t30760 c30760.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30760 : StrictCut c30760 := physical c30760 f30760 t30760 check30760
theorem check30763 : FifthStrict.CornerKernel.rawCheck f30763 t30763 c30763.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30763 : StrictCut c30763 := physical c30763 f30763 t30763 check30763
theorem check30826 : FifthStrict.CornerKernel.rawCheck f30826 t30826 c30826.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30826 : StrictCut c30826 := physical c30826 f30826 t30826 check30826
theorem check30900 : FifthStrict.CornerKernel.rawCheck f30900 t30900 c30900.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30900 : StrictCut c30900 := physical c30900 f30900 t30900 check30900
theorem check31010 : FifthStrict.CornerKernel.rawCheck f31010 t31010 c31010.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31010 : StrictCut c31010 := physical c31010 f31010 t31010 check31010
theorem check31092 : FifthStrict.CornerKernel.rawCheck f31092 t31092 c31092.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31092 : StrictCut c31092 := physical c31092 f31092 t31092 check31092
theorem check31135 : FifthStrict.CornerKernel.rawCheck f31135 t31135 c31135.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31135 : StrictCut c31135 := physical c31135 f31135 t31135 check31135
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30757
  · exact area30760
  · exact area30763
  · exact area30826
  · exact area30900
  · exact area31010
  · exact area31092
  · exact area31135
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0133
