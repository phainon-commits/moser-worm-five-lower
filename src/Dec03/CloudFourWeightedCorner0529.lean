import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0529
def c15710 : Cut := ⟨15710,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f15710 : AnnotatedLeaf := [⟨⟨16541926451728796,[4, 0, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6227024528920705,[9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26531469385983051,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22757173671295383,[9, 2, 1, 8, 4, 12]⟩,.terminal⟩]
def t15710 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (0,1) .done .done)) .done)
def c15730 : Cut := ⟨15730,[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f15730 : AnnotatedLeaf := [⟨⟨8232687772878759,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10799582042579375,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨35499188258419193,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17526135964050608,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15730 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c15731 : Cut := ⟨15731,[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9685714456904393,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15731 : AnnotatedLeaf := [⟨⟨8232687772878759,[0, 7, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10799582042579375,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35499188258419193,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17526135964050608,[0, 9, 8, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15731 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c15760 : Cut := ⟨15760,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15760 : AnnotatedLeaf := [⟨⟨35188897989444826,[0, 9, 2, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16549960657299277,[0, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14193809987933506,[0, 9, 8, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6124925403250325,[0, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15760 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (1,0) .done .done)))
def c15768 : Cut := ⟨15768,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f15768 : AnnotatedLeaf := [⟨⟨2834646307137666,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24512573932587962,[0, 9, 8, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26782809463264796,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17927564334937509,[0, 8, 1, 6, 12]⟩,.terminal⟩]
def t15768 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def c15840 : Cut := ⟨15840,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-13598483966856393),(-3630392732451959,0),(-2719696793371279,0),(0,3782184936596616)]⟩
def f15840 : AnnotatedLeaf := [⟨⟨24767346839418933,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨26734773303788538,[0, 6, 2, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4109304508020220,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16446169386700243,[0, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t15840 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)
def c15842 : Cut := ⟨15842,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(-3210197519731067,0),(-2719696793371279,0),(0,3840393061060454)]⟩
def f15842 : AnnotatedLeaf := [⟨⟨24767346839418933,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨26734773303788538,[0, 6, 2, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4109304508020220,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16446169386700243,[0, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t15842 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c15880 : Cut := ⟨15880,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f15880 : AnnotatedLeaf := [⟨⟨11548648546834934,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18251169098966697,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13635960977400329,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28621815414725973,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15880 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (1,3) .done .done)))
def cuts : List Cut := [c15710,c15730,c15731,c15760,c15768,c15840,c15842,c15880]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15710,t15710,c15710.box),(f15730,t15730,c15730.box),(f15731,t15731,c15731.box),(f15760,t15760,c15760.box),(f15768,t15768,c15768.box),(f15840,t15840,c15840.box),(f15842,t15842,c15842.box),(f15880,t15880,c15880.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15710 : FifthStrict.CornerKernel.rawCheck f15710 t15710 c15710.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15710 : StrictCut c15710 := physical c15710 f15710 t15710 check15710
theorem check15730 : FifthStrict.CornerKernel.rawCheck f15730 t15730 c15730.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15730 : StrictCut c15730 := physical c15730 f15730 t15730 check15730
theorem check15731 : FifthStrict.CornerKernel.rawCheck f15731 t15731 c15731.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15731 : StrictCut c15731 := physical c15731 f15731 t15731 check15731
theorem check15760 : FifthStrict.CornerKernel.rawCheck f15760 t15760 c15760.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15760 : StrictCut c15760 := physical c15760 f15760 t15760 check15760
theorem check15768 : FifthStrict.CornerKernel.rawCheck f15768 t15768 c15768.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15768 : StrictCut c15768 := physical c15768 f15768 t15768 check15768
theorem check15840 : FifthStrict.CornerKernel.rawCheck f15840 t15840 c15840.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15840 : StrictCut c15840 := physical c15840 f15840 t15840 check15840
theorem check15842 : FifthStrict.CornerKernel.rawCheck f15842 t15842 c15842.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15842 : StrictCut c15842 := physical c15842 f15842 t15842 check15842
theorem check15880 : FifthStrict.CornerKernel.rawCheck f15880 t15880 c15880.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15880 : StrictCut c15880 := physical c15880 f15880 t15880 check15880
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15710
  · exact area15730
  · exact area15731
  · exact area15760
  · exact area15768
  · exact area15840
  · exact area15842
  · exact area15880
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0529
