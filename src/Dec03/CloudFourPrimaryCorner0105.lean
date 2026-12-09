import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0105
def c1261 : Cut := ⟨1261,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-5112711476972357),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1261 : AnnotatedLeaf := [⟨⟨21068824571462400,[7, 1, 3, 4, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17365877615878912,[3, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33622891850586624,[0, 2, 7, 1, 3, 8, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t1261 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c2220 : Cut := ⟨2220,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(3399620991714097,3569602041299802),(-7534522176590841,-6458161865649292),(-1529829446271345,-1444838921478493),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f2220 : AnnotatedLeaf := [⟨⟨54454656897908480,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨15867341966935552,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨1735595173083904,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t2220 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) (.branch (1,1) .done .done) .done))
def c3788 : Cut := ⟨3788,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3788 : AnnotatedLeaf := [⟨⟨50360441027802880,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨5736248782258432,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨15960904227866624,[6, 2, 10, 1, 5, 4, 0]⟩,.terminal⟩]
def t3788 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c5795 : Cut := ⟨5795,[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-14618370264370623,-14278408165199213),(-9418152720738551,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-10000204061475405),(-4079545190056918,-2719696793371279),(-4193413302315428,-2152720621883098)]⟩
def f5795 : AnnotatedLeaf := [⟨⟨62430694017863168,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨8154383930140416,[2, 1, 5, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨1472516089924352,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩]
def t5795 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) .done .done)))
def c5863 : Cut := ⟨5863,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8501184168096869,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f5863 : AnnotatedLeaf := [⟨⟨24693541652391936,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨35639133004662528,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨11724919380873472,[9, 6, 2, 1, 8, 12]⟩,.terminal⟩]
def t5863 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) .done .done)))
def c8092 : Cut := ⟨8092,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-53826302170391)]⟩
def f8092 : AnnotatedLeaf := [⟨⟨16818188026122240,[7, 1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨10326838735588096,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨44912567276217600,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t8092 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)
def c8165 : Cut := ⟨8165,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f8165 : AnnotatedLeaf := [⟨⟨68098092242752768,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨1548309040881152,[6, 2, 10, 11, 5, 0]⟩,.terminal⟩,⟨⟨2411192754294016,[0, 6, 2, 10, 1, 11]⟩,.terminal⟩]
def t8165 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) .done .done)))
def c8243 : Cut := ⟨8243,[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f8243 : AnnotatedLeaf := [⟨⟨47977613146211840,[6, 4, 7, 0, 8, 5, 3, 1]⟩,.terminal⟩,⟨⟨14837663807168512,[2, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨9242317084547584,[4, 0, 9, 2, 3, 1, 11, 6]⟩,.terminal⟩]
def t8243 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c1261,c2220,c3788,c5795,c5863,c8092,c8165,c8243]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1261,t1261,c1261.box),(f2220,t2220,c2220.box),(f3788,t3788,c3788.box),(f5795,t5795,c5795.box),(f5863,t5863,c5863.box),(f8092,t8092,c8092.box),(f8165,t8165,c8165.box),(f8243,t8243,c8243.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1261 : FifthStrict.CornerKernel.rawCheck f1261 t1261 c1261.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1261 : StrictCut c1261 := physical c1261 f1261 t1261 check1261
theorem check2220 : FifthStrict.CornerKernel.rawCheck f2220 t2220 c2220.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2220 : StrictCut c2220 := physical c2220 f2220 t2220 check2220
theorem check3788 : FifthStrict.CornerKernel.rawCheck f3788 t3788 c3788.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3788 : StrictCut c3788 := physical c3788 f3788 t3788 check3788
theorem check5795 : FifthStrict.CornerKernel.rawCheck f5795 t5795 c5795.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5795 : StrictCut c5795 := physical c5795 f5795 t5795 check5795
theorem check5863 : FifthStrict.CornerKernel.rawCheck f5863 t5863 c5863.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5863 : StrictCut c5863 := physical c5863 f5863 t5863 check5863
theorem check8092 : FifthStrict.CornerKernel.rawCheck f8092 t8092 c8092.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8092 : StrictCut c8092 := physical c8092 f8092 t8092 check8092
theorem check8165 : FifthStrict.CornerKernel.rawCheck f8165 t8165 c8165.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8165 : StrictCut c8165 := physical c8165 f8165 t8165 check8165
theorem check8243 : FifthStrict.CornerKernel.rawCheck f8243 t8243 c8243.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8243 : StrictCut c8243 := physical c8243 f8243 t8243 check8243
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1261
  · exact area2220
  · exact area3788
  · exact area5795
  · exact area5863
  · exact area8092
  · exact area8165
  · exact area8243
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0105
