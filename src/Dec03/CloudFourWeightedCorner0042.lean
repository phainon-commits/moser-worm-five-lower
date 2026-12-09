import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0042
def c8592 : Cut := ⟨8592,[(16506554754733027,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-10878787173485114),(8992412315868468,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f8592 : AnnotatedLeaf := [⟨⟨10537956987471129,[4, 0, 9, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34733794079815391,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26785842970641415,[4, 0, 2, 10, 1]⟩,.terminal⟩]
def t8592 : CornerProof.Search := (.branch (0,0) .done .done)
def c8610 : Cut := ⟨8610,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8610 : AnnotatedLeaf := [⟨⟨13089198041903697,[9, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11212469174112940,[9, 5, 6, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47755926821911297,[0, 5, 6, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t8610 : CornerProof.Search := (.branch (2,3) .done .done)
def c8620 : Cut := ⟨8620,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8620 : AnnotatedLeaf := [⟨⟨6357709898265413,[0, 9, 8, 5, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27403757924987942,[0, 9, 5, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38296126214674579,[0, 9, 8, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t8620 : CornerProof.Search := (.branch (0,1) .done .done)
def c8792 : Cut := ⟨8792,[(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8792 : AnnotatedLeaf := [⟨⟨38550433715289212,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3349652599085301,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30157507723553422,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t8792 : CornerProof.Search := (.branch (0,1) .done .done)
def c8914 : Cut := ⟨8914,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f8914 : AnnotatedLeaf := [⟨⟨27227304441805822,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17320944669889665,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27509344926232447,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t8914 : CornerProof.Search := (.branch (1,3) .done .done)
def c8997 : Cut := ⟨8997,[(70742377520284405,71921417145622478),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8997 : AnnotatedLeaf := [⟨⟨9662181959901079,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19374623875470832,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨43020788202556023,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8997 : CornerProof.Search := (.branch (2,3) .done .done)
def c9212 : Cut := ⟨9212,[(0,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9212 : AnnotatedLeaf := [⟨⟨3214780602099441,[9, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨65925847806934347,[9, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2916965628894147,[9, 7, 10, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t9212 : CornerProof.Search := (.branch (2,3) .done .done)
def c9430 : Cut := ⟨9430,[(14148475504056880,16506554754733027),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9430 : AnnotatedLeaf := [⟨⟨13960790702600597,[4, 12, 0, 2, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15415914190555140,[4, 12, 0, 2, 6, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨42680889144772197,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t9430 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c8592,c8610,c8620,c8792,c8914,c8997,c9212,c9430]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8592,t8592,c8592.box),(f8610,t8610,c8610.box),(f8620,t8620,c8620.box),(f8792,t8792,c8792.box),(f8914,t8914,c8914.box),(f8997,t8997,c8997.box),(f9212,t9212,c9212.box),(f9430,t9430,c9430.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8592 : FifthStrict.CornerKernel.rawCheck f8592 t8592 c8592.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8592 : StrictCut c8592 := physical c8592 f8592 t8592 check8592
theorem check8610 : FifthStrict.CornerKernel.rawCheck f8610 t8610 c8610.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8610 : StrictCut c8610 := physical c8610 f8610 t8610 check8610
theorem check8620 : FifthStrict.CornerKernel.rawCheck f8620 t8620 c8620.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8620 : StrictCut c8620 := physical c8620 f8620 t8620 check8620
theorem check8792 : FifthStrict.CornerKernel.rawCheck f8792 t8792 c8792.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8792 : StrictCut c8792 := physical c8792 f8792 t8792 check8792
theorem check8914 : FifthStrict.CornerKernel.rawCheck f8914 t8914 c8914.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8914 : StrictCut c8914 := physical c8914 f8914 t8914 check8914
theorem check8997 : FifthStrict.CornerKernel.rawCheck f8997 t8997 c8997.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8997 : StrictCut c8997 := physical c8997 f8997 t8997 check8997
theorem check9212 : FifthStrict.CornerKernel.rawCheck f9212 t9212 c9212.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9212 : StrictCut c9212 := physical c9212 f9212 t9212 check9212
theorem check9430 : FifthStrict.CornerKernel.rawCheck f9430 t9430 c9430.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9430 : StrictCut c9430 := physical c9430 f9430 t9430 check9430
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8592
  · exact area8610
  · exact area8620
  · exact area8792
  · exact area8914
  · exact area8997
  · exact area9212
  · exact area9430
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0042
