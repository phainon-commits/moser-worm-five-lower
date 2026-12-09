import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0040
def c7051 : Cut := ⟨7051,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9665078603123810),(-4079545190056918,-2719696793371279),(-2152720621883098,-1052623098313574)]⟩
def f7051 : AnnotatedLeaf := [⟨⟨15975571256044107,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨11775516333228609,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44306506448655218,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t7051 : CornerProof.Search := (.branch (0,1) .done .done)
def c7066 : Cut := ⟨7066,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f7066 : AnnotatedLeaf := [⟨⟨454147382391424,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨43943084089125607,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨27660362566410904,[0, 6, 2, 7, 1, 11, 5, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t7066 : CornerProof.Search := (.branch (2,0) .done .done)
def c7281 : Cut := ⟨7281,[(0,2358079250676146),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,11301783264886259),(-15833427707856318,-13598483966856393),(13261158950446788,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7281 : AnnotatedLeaf := [⟨⟨357649221095970,[5, 0, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37338137617886241,[5, 12, 0, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34361807198945724,[5, 0, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t7281 : CornerProof.Search := (.branch (1,1) .done .done)
def c7284 : Cut := ⟨7284,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12877486129264021),(-13598483966856393,-10878787173485114),(13180408328264124,15069044353181679),(-2719696793371279,0),(47033432780436,2152720621883097)]⟩
def f7284 : AnnotatedLeaf := [⟨⟨4184405382484746,[4, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨2671476932305007,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨65201711723138182,[5, 0, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t7284 : CornerProof.Search := (.branch (2,1) .done .done)
def c7353 : Cut := ⟨7353,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f7353 : AnnotatedLeaf := [⟨⟨49060100531053080,[0, 6, 2, 3, 4, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2141287099321910,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20856206407552944,[0, 9, 6, 2, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t7353 : CornerProof.Search := (.branch (1,0) .done .done)
def c7412 : Cut := ⟨7412,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f7412 : AnnotatedLeaf := [⟨⟨7834060550974923,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨12589352166173131,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨51634181320779881,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t7412 : CornerProof.Search := (.branch (2,1) .done .done)
def c7487 : Cut := ⟨7487,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7487 : AnnotatedLeaf := [⟨⟨4121244883697869,[4, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29054778800764822,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38881570353465243,[8, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t7487 : CornerProof.Search := (.branch (1,1) .done .done)
def c7652 : Cut := ⟨7652,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f7652 : AnnotatedLeaf := [⟨⟨7678594130110272,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨27635481988277967,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨36743517919539695,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t7652 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c7051,c7066,c7281,c7284,c7353,c7412,c7487,c7652]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7051,t7051,c7051.box),(f7066,t7066,c7066.box),(f7281,t7281,c7281.box),(f7284,t7284,c7284.box),(f7353,t7353,c7353.box),(f7412,t7412,c7412.box),(f7487,t7487,c7487.box),(f7652,t7652,c7652.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7051 : FifthStrict.CornerKernel.rawCheck f7051 t7051 c7051.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7051 : StrictCut c7051 := physical c7051 f7051 t7051 check7051
theorem check7066 : FifthStrict.CornerKernel.rawCheck f7066 t7066 c7066.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7066 : StrictCut c7066 := physical c7066 f7066 t7066 check7066
theorem check7281 : FifthStrict.CornerKernel.rawCheck f7281 t7281 c7281.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7281 : StrictCut c7281 := physical c7281 f7281 t7281 check7281
theorem check7284 : FifthStrict.CornerKernel.rawCheck f7284 t7284 c7284.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7284 : StrictCut c7284 := physical c7284 f7284 t7284 check7284
theorem check7353 : FifthStrict.CornerKernel.rawCheck f7353 t7353 c7353.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7353 : StrictCut c7353 := physical c7353 f7353 t7353 check7353
theorem check7412 : FifthStrict.CornerKernel.rawCheck f7412 t7412 c7412.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7412 : StrictCut c7412 := physical c7412 f7412 t7412 check7412
theorem check7487 : FifthStrict.CornerKernel.rawCheck f7487 t7487 c7487.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7487 : StrictCut c7487 := physical c7487 f7487 t7487 check7487
theorem check7652 : FifthStrict.CornerKernel.rawCheck f7652 t7652 c7652.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7652 : StrictCut c7652 := physical c7652 f7652 t7652 check7652
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7051
  · exact area7066
  · exact area7281
  · exact area7284
  · exact area7353
  · exact area7412
  · exact area7487
  · exact area7652
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0040
