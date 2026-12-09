import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0450
def c9618 : Cut := ⟨9618,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f9618 : AnnotatedLeaf := [⟨⟨41406676911173790,[0, 2, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30650917126754145,[0, 2, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t9618 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done))
def c9630 : Cut := ⟨9630,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9630 : AnnotatedLeaf := [⟨⟨35834316887304926,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36223277150623009,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9630 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c9721 : Cut := ⟨9721,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8450550017342357,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-798541536552377)]⟩
def f9721 : AnnotatedLeaf := [⟨⟨32152407514744273,[6, 2, 10, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39905186523183662,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t9721 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)
def c9735 : Cut := ⟨9735,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16795750391049381),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9724382723592965),(-5439393586742557,-2719696793371279),(-2152720621883098,-1168764087232025)]⟩
def f9735 : AnnotatedLeaf := [⟨⟨17957405276053625,[2, 10, 1, 12, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨54100188761874310,[2, 1, 11, 12, 4, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t9735 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)
def c9898 : Cut := ⟨9898,[(56593902016227524,61310060517579817),(88427971900355503,91965090776369723),(0,3537118876014220),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9898 : AnnotatedLeaf := [⟨⟨45276624682659276,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26780969355268659,[0, 8, 2, 1, 3, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t9898 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,1) .done .done)))
def c10617 : Cut := ⟨10617,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10480301472695968,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f10617 : AnnotatedLeaf := [⟨⟨1941159741960522,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨70116434295967413,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t10617 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c10771 : Cut := ⟨10771,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12768073157900890),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10771 : AnnotatedLeaf := [⟨⟨17250048877761356,[5, 9, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨54807545160166579,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10771 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c10982 : Cut := ⟨10982,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-68928853304801)]⟩
def f10982 : AnnotatedLeaf := [⟨⟨25446805491661072,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46610788546266863,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10982 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
def cuts : List Cut := [c9618,c9630,c9721,c9735,c9898,c10617,c10771,c10982]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9618,t9618,c9618.box),(f9630,t9630,c9630.box),(f9721,t9721,c9721.box),(f9735,t9735,c9735.box),(f9898,t9898,c9898.box),(f10617,t10617,c10617.box),(f10771,t10771,c10771.box),(f10982,t10982,c10982.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9618 : FifthStrict.CornerKernel.rawCheck f9618 t9618 c9618.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9618 : StrictCut c9618 := physical c9618 f9618 t9618 check9618
theorem check9630 : FifthStrict.CornerKernel.rawCheck f9630 t9630 c9630.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9630 : StrictCut c9630 := physical c9630 f9630 t9630 check9630
theorem check9721 : FifthStrict.CornerKernel.rawCheck f9721 t9721 c9721.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9721 : StrictCut c9721 := physical c9721 f9721 t9721 check9721
theorem check9735 : FifthStrict.CornerKernel.rawCheck f9735 t9735 c9735.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9735 : StrictCut c9735 := physical c9735 f9735 t9735 check9735
theorem check9898 : FifthStrict.CornerKernel.rawCheck f9898 t9898 c9898.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9898 : StrictCut c9898 := physical c9898 f9898 t9898 check9898
theorem check10617 : FifthStrict.CornerKernel.rawCheck f10617 t10617 c10617.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10617 : StrictCut c10617 := physical c10617 f10617 t10617 check10617
theorem check10771 : FifthStrict.CornerKernel.rawCheck f10771 t10771 c10771.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10771 : StrictCut c10771 := physical c10771 f10771 t10771 check10771
theorem check10982 : FifthStrict.CornerKernel.rawCheck f10982 t10982 c10982.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10982 : StrictCut c10982 := physical c10982 f10982 t10982 check10982
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9618
  · exact area9630
  · exact area9721
  · exact area9735
  · exact area9898
  · exact area10617
  · exact area10771
  · exact area10982
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0450
