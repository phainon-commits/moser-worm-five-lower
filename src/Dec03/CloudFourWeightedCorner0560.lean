import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0560
def c33653 : Cut := ⟨33653,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f33653 : AnnotatedLeaf := [⟨⟨10721301554720331,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12876944400272042,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24848505667871822,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨23610842415063738,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩]
def t33653 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)
def c33693 : Cut := ⟨33693,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33693 : AnnotatedLeaf := [⟨⟨42168256144576442,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4129073869232496,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15659920659517954,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10100343364601042,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33693 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c33697 : Cut := ⟨33697,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33697 : AnnotatedLeaf := [⟨⟨18952923720945534,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨14056613453556373,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26992679079187837,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12055377784238190,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33697 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c33893 : Cut := ⟨33893,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
def f33893 : AnnotatedLeaf := [⟨⟨21736830839144152,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨15623238228063472,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13394122144981364,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21303402825738946,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33893 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)
def c34096 : Cut := ⟨34096,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(2652839157010665,3537118876014220),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8703933341017326),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def f34096 : AnnotatedLeaf := [⟨⟨33125134738055662,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9902275701507634,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨16116634588839674,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12913549009524964,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t34096 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)
def c2436 : Cut := ⟨2436,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2436 : AnnotatedLeaf := [⟨⟨15126089684250527,[0, 9, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9186514721619563,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14410532411180802,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6260044915161561,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27074412305715481,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2436 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done))
def c2445 : Cut := ⟨2445,[(61310060517579817,66026219018932111),(90196531338362613,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6458161865649292),(2719696793371278,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f2445 : AnnotatedLeaf := [⟨⟨6831187312621827,[0, 9, 8, 2, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7922464554335543,[0, 9, 8, 2, 3, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨9421616385168764,[2, 5, 3, 7, 12, 0, 9]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13453368763490477,[2, 5, 10, 3, 7, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨34428957022311322,[2, 5, 10, 11, 7, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t2445 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c2448 : Cut := ⟨2448,[(56593902016227524,61310060517579817),(91080811057366168,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,4079545190056917),(-6996342021120067,-6458161865649292),(0,4079545190056917),(-2152720621883098,0)]⟩
def f2448 : AnnotatedLeaf := [⟨⟨10383352241699336,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1306308849017030,[0, 2, 5, 10, 1, 7]⟩,.terminal⟩,⟨⟨11600720114076034,[0, 9, 8, 2, 5, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16903665446051316,[0, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31863547387084217,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2448 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,1) .done .done) .done) .done)
def cuts : List Cut := [c33653,c33693,c33697,c33893,c34096,c2436,c2445,c2448]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33653,t33653,c33653.box),(f33693,t33693,c33693.box),(f33697,t33697,c33697.box),(f33893,t33893,c33893.box),(f34096,t34096,c34096.box),(f2436,t2436,c2436.box),(f2445,t2445,c2445.box),(f2448,t2448,c2448.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33653 : FifthStrict.CornerKernel.rawCheck f33653 t33653 c33653.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33653 : StrictCut c33653 := physical c33653 f33653 t33653 check33653
theorem check33693 : FifthStrict.CornerKernel.rawCheck f33693 t33693 c33693.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33693 : StrictCut c33693 := physical c33693 f33693 t33693 check33693
theorem check33697 : FifthStrict.CornerKernel.rawCheck f33697 t33697 c33697.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33697 : StrictCut c33697 := physical c33697 f33697 t33697 check33697
theorem check33893 : FifthStrict.CornerKernel.rawCheck f33893 t33893 c33893.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33893 : StrictCut c33893 := physical c33893 f33893 t33893 check33893
theorem check34096 : FifthStrict.CornerKernel.rawCheck f34096 t34096 c34096.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34096 : StrictCut c34096 := physical c34096 f34096 t34096 check34096
theorem check2436 : FifthStrict.CornerKernel.rawCheck f2436 t2436 c2436.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2436 : StrictCut c2436 := physical c2436 f2436 t2436 check2436
theorem check2445 : FifthStrict.CornerKernel.rawCheck f2445 t2445 c2445.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2445 : StrictCut c2445 := physical c2445 f2445 t2445 check2445
theorem check2448 : FifthStrict.CornerKernel.rawCheck f2448 t2448 c2448.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2448 : StrictCut c2448 := physical c2448 f2448 t2448 check2448
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33653
  · exact area33693
  · exact area33697
  · exact area33893
  · exact area34096
  · exact area2436
  · exact area2445
  · exact area2448
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0560
