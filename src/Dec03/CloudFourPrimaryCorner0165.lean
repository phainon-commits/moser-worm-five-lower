import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0165
def c1167 : Cut := ⟨1167,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-4305441243766195,-2152720621883098)]⟩
def f1167 : AnnotatedLeaf := [⟨⟨13662009559766528,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨20628835680290048,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨839076527002624,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35052888665789952,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1874783605078784,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t1167 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done))
def c1183 : Cut := ⟨1183,[(56593902016227524,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-5919981710178518,-5650891632443131),(0,1359848396685639),(-2152720621883098,0)]⟩
def f1183 : AnnotatedLeaf := [⟨⟨53424128145083136,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7284291830569216,[1, 4, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6185385337136896,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4464239796203520,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨699548928935168,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t1183 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done)
def c1387 : Cut := ⟨1387,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6297814263364512,-4305441243766195),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f1387 : AnnotatedLeaf := [⟨⟨33456112097601536,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨3478979885084672,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨21563746780318976,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12703606394245632,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨855148880677120,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t1387 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)
def c1388 : Cut := ⟨1388,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6209098394736896,-4305441243766195),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f1388 : AnnotatedLeaf := [⟨⟨33456112097601536,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨3478979885084672,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨21563746780318976,[0, 6, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12703606394245632,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨855148880677120,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t1388 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)
def c1468 : Cut := ⟨1468,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-7265432098855454,-6996342021120067),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f1468 : AnnotatedLeaf := [⟨⟨15203222595015168,[6, 2, 7, 1, 3, 8, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34962568233689088,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7960502497709056,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨11650131813840896,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2281168897673728,[0, 6, 2, 1, 4]⟩,.terminal⟩]
def t1468 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done)
def c2005 : Cut := ⟨2005,[(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(5305678314021330,6189958033024885),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2005 : AnnotatedLeaf := [⟨⟨26960264362120960,[6, 2, 7, 10, 1, 11, 8, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23761770957157376,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13409079695562496,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4168171390647552,[7, 1, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3758307632439552,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩]
def t2005 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done))
def c2038 : Cut := ⟨2038,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(0,3537118876014220),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10499106343012047,-8938082331115751),(-5439393586742557,-4079545190056918),(-2152720621883098,-1406132610632066)]⟩
def f2038 : AnnotatedLeaf := [⟨⟨26457711844748800,[6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 8 true (.side 2 true) (.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨20453537569336576,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11433036056940032,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8653032399227136,[4, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5060276167675392,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2038 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)
def c2048 : Cut := ⟨2048,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-8341792409797002),(-10878787173485114,-10198862975142295),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f2048 : AnnotatedLeaf := [⟨⟨32597351408013312,[7, 1, 8, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨17549020572278016,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17378327331634432,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3711474532093696,[1, 4, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨821420193908480,[7, 1, 11, 3, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t2048 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done)
def cuts : List Cut := [c1167,c1183,c1387,c1388,c1468,c2005,c2038,c2048]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1167,t1167,c1167.box),(f1183,t1183,c1183.box),(f1387,t1387,c1387.box),(f1388,t1388,c1388.box),(f1468,t1468,c1468.box),(f2005,t2005,c2005.box),(f2038,t2038,c2038.box),(f2048,t2048,c2048.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1167 : FifthStrict.CornerKernel.rawCheck f1167 t1167 c1167.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1167 : StrictCut c1167 := physical c1167 f1167 t1167 check1167
theorem check1183 : FifthStrict.CornerKernel.rawCheck f1183 t1183 c1183.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1183 : StrictCut c1183 := physical c1183 f1183 t1183 check1183
theorem check1387 : FifthStrict.CornerKernel.rawCheck f1387 t1387 c1387.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1387 : StrictCut c1387 := physical c1387 f1387 t1387 check1387
theorem check1388 : FifthStrict.CornerKernel.rawCheck f1388 t1388 c1388.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1388 : StrictCut c1388 := physical c1388 f1388 t1388 check1388
theorem check1468 : FifthStrict.CornerKernel.rawCheck f1468 t1468 c1468.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1468 : StrictCut c1468 := physical c1468 f1468 t1468 check1468
theorem check2005 : FifthStrict.CornerKernel.rawCheck f2005 t2005 c2005.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2005 : StrictCut c2005 := physical c2005 f2005 t2005 check2005
theorem check2038 : FifthStrict.CornerKernel.rawCheck f2038 t2038 c2038.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2038 : StrictCut c2038 := physical c2038 f2038 t2038 check2038
theorem check2048 : FifthStrict.CornerKernel.rawCheck f2048 t2048 c2048.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2048 : StrictCut c2048 := physical c2048 f2048 t2048 check2048
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1167
  · exact area1183
  · exact area1387
  · exact area1388
  · exact area1468
  · exact area2005
  · exact area2038
  · exact area2048
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0165
