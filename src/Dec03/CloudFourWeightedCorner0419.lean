import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0419
def c19408 : Cut := ⟨19408,[(63668139768255964,64847179393594037),(332489174345336692,339563412097365133),(0,7074237752028440),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,-2361175315099478),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19408 : AnnotatedLeaf := [⟨⟨2046081291429674,[0, 9, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5132055338091837,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨31960474330804096,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12074154347975189,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9127624932316126,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11717203797311010,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19408 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c19621 : Cut := ⟨19621,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f19621 : AnnotatedLeaf := [⟨⟨32135758823814592,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨300256140078295,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9798427449901677,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1774383089078084,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1638914235826028,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26409854299229257,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19621 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c19719 : Cut := ⟨19719,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f19719 : AnnotatedLeaf := [⟨⟨3185608301296795,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4167201996363363,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23304570281821381,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14416046416807818,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3392916414284153,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23591250627354423,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t19719 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c19803 : Cut := ⟨19803,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,10611356628042660),(679924198342819,1359848396685639),(-5381801554707744,-4305441243766195),(-3399620991714099,-2719696793371279),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f19803 : AnnotatedLeaf := [⟨⟨4807195065278892,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨712064353968395,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25152807650835373,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17638169687747067,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10450590768030434,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13296766512067773,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19803 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c19809 : Cut := ⟨19809,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(2719696793371278,4079545190056917),(0,4305441243766194)]⟩
def f19809 : AnnotatedLeaf := [⟨⟨354374636146885,[0, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨4036754548478985,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16302492541271412,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16992589849445002,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20239349107407296,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14132033355178351,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t19809 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done .done))
def c19901 : Cut := ⟨19901,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,10611356628042660),(16318180760227669,20397725950284586),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19901 : AnnotatedLeaf := [⟨⟨7258827717613844,[2, 7, 3, 1, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10546446720050190,[2, 7, 10, 11, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨19026608212241358,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7462796392847863,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨25681676879833969,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2081238115340709,[0, 9, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t19901 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c20331 : Cut := ⟨20331,[(58951981266903670,60131020892241743),(325414936593308252,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f20331 : AnnotatedLeaf := [⟨⟨9091734116498011,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2623940895182215,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17716099796229628,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1642384816142886,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32468410656609643,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨8515023757265550,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20331 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c20351 : Cut := ⟨20351,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f20351 : AnnotatedLeaf := [⟨⟨8185042146964418,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7918271098511183,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7464508863960276,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12720827672342027,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23091290107491781,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12677654148658247,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20351 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c19408,c19621,c19719,c19803,c19809,c19901,c20331,c20351]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19408,t19408,c19408.box),(f19621,t19621,c19621.box),(f19719,t19719,c19719.box),(f19803,t19803,c19803.box),(f19809,t19809,c19809.box),(f19901,t19901,c19901.box),(f20331,t20331,c20331.box),(f20351,t20351,c20351.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19408 : FifthStrict.CornerKernel.rawCheck f19408 t19408 c19408.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19408 : StrictCut c19408 := physical c19408 f19408 t19408 check19408
theorem check19621 : FifthStrict.CornerKernel.rawCheck f19621 t19621 c19621.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19621 : StrictCut c19621 := physical c19621 f19621 t19621 check19621
theorem check19719 : FifthStrict.CornerKernel.rawCheck f19719 t19719 c19719.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19719 : StrictCut c19719 := physical c19719 f19719 t19719 check19719
theorem check19803 : FifthStrict.CornerKernel.rawCheck f19803 t19803 c19803.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19803 : StrictCut c19803 := physical c19803 f19803 t19803 check19803
theorem check19809 : FifthStrict.CornerKernel.rawCheck f19809 t19809 c19809.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19809 : StrictCut c19809 := physical c19809 f19809 t19809 check19809
theorem check19901 : FifthStrict.CornerKernel.rawCheck f19901 t19901 c19901.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19901 : StrictCut c19901 := physical c19901 f19901 t19901 check19901
theorem check20331 : FifthStrict.CornerKernel.rawCheck f20331 t20331 c20331.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20331 : StrictCut c20331 := physical c20331 f20331 t20331 check20331
theorem check20351 : FifthStrict.CornerKernel.rawCheck f20351 t20351 c20351.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20351 : StrictCut c20351 := physical c20351 f20351 t20351 check20351
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19408
  · exact area19621
  · exact area19719
  · exact area19803
  · exact area19809
  · exact area19901
  · exact area20331
  · exact area20351
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0419
