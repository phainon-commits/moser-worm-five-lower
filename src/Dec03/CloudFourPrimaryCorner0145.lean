import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0145
def c936 : Cut := ⟨936,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-19037877553598949,-17678029156913310),(-1076360310941549,-538180155470775),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-269090077735388,0)]⟩
def f936 : AnnotatedLeaf := [⟨⟨33148510863660544,[10, 1, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38909083174267392,[10, 1, 3, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t936 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))
def c1230 : Cut := ⟨1230,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-4439986282633889,-4305441243766195),(0,339962099171409),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1230 : AnnotatedLeaf := [⟨⟨14956200057788416,[5, 0, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨57101393980139520,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1230 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)
def c2036 : Cut := ⟨2036,[(73100456770960552,74279496396298625),(345311230270888240,345532300200639129),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-8879972565267777,-8610882487532389),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1408633729721122)]⟩
def f2036 : AnnotatedLeaf := [⟨⟨65406069903655936,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨6651524134272000,[2, 1, 3, 5, 0, 6]⟩,.terminal⟩]
def t2036 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))))
def c3299 : Cut := ⟨3299,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f3299 : AnnotatedLeaf := [⟨⟨52614326205140480,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨19443267832787456,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t3299 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done)
def c3302 : Cut := ⟨3302,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f3302 : AnnotatedLeaf := [⟨⟨56222452482461440,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨15835141555466496,[2, 1, 3, 5, 12, 0, 9, 6]⟩,.terminal⟩]
def t3302 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done .done)) .done) .done)
def c6990 : Cut := ⟨6990,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-49352966732517)]⟩
def f6990 : AnnotatedLeaf := [⟨⟨46113284251243264,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨25944309786684672,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t6990 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)
def c9260 : Cut := ⟨9260,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9260 : AnnotatedLeaf := [⟨⟨31833068025707008,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨40224526012220928,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩]
def t9260 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))
def c11462 : Cut := ⟨11462,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8855396962533169),(-5439393586742557,-4079545190056918),(-2152720621883098,-171322694432696)]⟩
def f11462 : AnnotatedLeaf := [⟨⟨58154260878321664,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13903333159606272,[6, 2, 7, 1, 11, 12, 0, 9]⟩,.terminal⟩]
def t11462 : CornerProof.Search := (.branch (2,1) (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done)
def cuts : List Cut := [c936,c1230,c2036,c3299,c3302,c6990,c9260,c11462]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f936,t936,c936.box),(f1230,t1230,c1230.box),(f2036,t2036,c2036.box),(f3299,t3299,c3299.box),(f3302,t3302,c3302.box),(f6990,t6990,c6990.box),(f9260,t9260,c9260.box),(f11462,t11462,c11462.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check936 : FifthStrict.CornerKernel.rawCheck f936 t936 c936.box = true := check_of_batch batchCheckOK 0 rfl
theorem area936 : StrictCut c936 := physical c936 f936 t936 check936
theorem check1230 : FifthStrict.CornerKernel.rawCheck f1230 t1230 c1230.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1230 : StrictCut c1230 := physical c1230 f1230 t1230 check1230
theorem check2036 : FifthStrict.CornerKernel.rawCheck f2036 t2036 c2036.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2036 : StrictCut c2036 := physical c2036 f2036 t2036 check2036
theorem check3299 : FifthStrict.CornerKernel.rawCheck f3299 t3299 c3299.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3299 : StrictCut c3299 := physical c3299 f3299 t3299 check3299
theorem check3302 : FifthStrict.CornerKernel.rawCheck f3302 t3302 c3302.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3302 : StrictCut c3302 := physical c3302 f3302 t3302 check3302
theorem check6990 : FifthStrict.CornerKernel.rawCheck f6990 t6990 c6990.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6990 : StrictCut c6990 := physical c6990 f6990 t6990 check6990
theorem check9260 : FifthStrict.CornerKernel.rawCheck f9260 t9260 c9260.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9260 : StrictCut c9260 := physical c9260 f9260 t9260 check9260
theorem check11462 : FifthStrict.CornerKernel.rawCheck f11462 t11462 c11462.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11462 : StrictCut c11462 := physical c11462 f11462 t11462 check11462
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area936
  · exact area1230
  · exact area2036
  · exact area3299
  · exact area3302
  · exact area6990
  · exact area9260
  · exact area11462
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0145
