import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0702
def c12639 : Cut := ⟨12639,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f12639 : AnnotatedLeaf := [⟨⟨2955265606302627,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24179420643040165,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2153069020350270,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42769838768234872,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t12639 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))
def c12680 : Cut := ⟨12680,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12680 : AnnotatedLeaf := [⟨⟨33954455964131716,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨11115445857526285,[2, 10, 3, 5, 0]⟩,.terminal⟩,⟨⟨25872452077543716,[7, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨1115240138726217,[0, 9, 7, 3, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t12680 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,3) .done .done)) .done))
def c12872 : Cut := ⟨12872,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12872 : AnnotatedLeaf := [⟨⟨2358161362113654,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5958467887326956,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26397335877532236,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37343628910955089,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12872 : CornerProof.Search := (.branch (0,3) (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done .done)) .done) .done)
def c12949 : Cut := ⟨12949,[(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2287265660750792,-2152720621883098)]⟩
def f12949 : AnnotatedLeaf := [⟨⟨15057461527285646,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17231624759772174,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19359027585702075,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20409480165168039,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩]
def t12949 : CornerProof.Search := (.branch (0,1) (.branch (1,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done)
def c13027 : Cut := ⟨13027,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8605180570116168,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f13027 : AnnotatedLeaf := [⟨⟨17954236957747134,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25509642930744234,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19222011780799200,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9371702368637365,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t13027 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (1,3) .done .done) .done) (.branch (2,3) .done .done))
def c13127 : Cut := ⟨13127,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f13127 : AnnotatedLeaf := [⟨⟨13770642745552710,[0, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨16055827202843700,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16961161552524800,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨25269962537006724,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t13127 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,0) (.branch (2,3) .done .done) .done) .done))
def c13178 : Cut := ⟨13178,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f13178 : AnnotatedLeaf := [⟨⟨23221947652098635,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9247768576468197,[7, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨25500969527774720,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14086908281586382,[9, 8, 3, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t13178 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done)
def c13285 : Cut := ⟨13285,[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-7534522176590841,-6458161865649292),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f13285 : AnnotatedLeaf := [⟨⟨8514349666988349,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12253614938848153,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨5328264419662225,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨45961365012429207,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t13285 : CornerProof.Search := (.branch (0,0) (.branch (1,1) (.branch (0,1) (.branch (2,3) .done .done) .done) .done) .done)
def cuts : List Cut := [c12639,c12680,c12872,c12949,c13027,c13127,c13178,c13285]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12639,t12639,c12639.box),(f12680,t12680,c12680.box),(f12872,t12872,c12872.box),(f12949,t12949,c12949.box),(f13027,t13027,c13027.box),(f13127,t13127,c13127.box),(f13178,t13178,c13178.box),(f13285,t13285,c13285.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12639 : FifthStrict.CornerKernel.rawCheck f12639 t12639 c12639.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12639 : StrictCut c12639 := physical c12639 f12639 t12639 check12639
theorem check12680 : FifthStrict.CornerKernel.rawCheck f12680 t12680 c12680.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12680 : StrictCut c12680 := physical c12680 f12680 t12680 check12680
theorem check12872 : FifthStrict.CornerKernel.rawCheck f12872 t12872 c12872.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12872 : StrictCut c12872 := physical c12872 f12872 t12872 check12872
theorem check12949 : FifthStrict.CornerKernel.rawCheck f12949 t12949 c12949.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12949 : StrictCut c12949 := physical c12949 f12949 t12949 check12949
theorem check13027 : FifthStrict.CornerKernel.rawCheck f13027 t13027 c13027.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13027 : StrictCut c13027 := physical c13027 f13027 t13027 check13027
theorem check13127 : FifthStrict.CornerKernel.rawCheck f13127 t13127 c13127.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13127 : StrictCut c13127 := physical c13127 f13127 t13127 check13127
theorem check13178 : FifthStrict.CornerKernel.rawCheck f13178 t13178 c13178.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13178 : StrictCut c13178 := physical c13178 f13178 t13178 check13178
theorem check13285 : FifthStrict.CornerKernel.rawCheck f13285 t13285 c13285.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13285 : StrictCut c13285 := physical c13285 f13285 t13285 check13285
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12639
  · exact area12680
  · exact area12872
  · exact area12949
  · exact area13027
  · exact area13127
  · exact area13178
  · exact area13285
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0702
