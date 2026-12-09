import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0420
def c20447 : Cut := ⟨20447,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f20447 : AnnotatedLeaf := [⟨⟨3836543604108302,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18390915741737325,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5059883681942431,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24758011514638955,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7240877039776025,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12771362455724895,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20447 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c20595 : Cut := ⟨20595,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f20595 : AnnotatedLeaf := [⟨⟨12596851835906152,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5810709389428239,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16304989952815690,[4, 0, 9, 6, 2, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6206713354225120,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18404409065886355,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12733920439666377,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20595 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c20703 : Cut := ⟨20703,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-13598483966856393,-12238635570170754),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f20703 : AnnotatedLeaf := [⟨⟨20466875191740753,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨13418065298213099,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5747685085304803,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1166247043414686,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16093818848724257,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15164902570530335,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20703 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c20851 : Cut := ⟨20851,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3399620991714097),(-7534522176590841,-5381801554707744),(-2039772595028460,-1359848396685640),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f20851 : AnnotatedLeaf := [⟨⟨5995287588498080,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2712634644752403,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3259096523621144,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2384988476431568,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17594664753593310,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40110922051031428,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t20851 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c20883 : Cut := ⟨20883,[(68384298269608258,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,10611356628042660),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
def f20883 : AnnotatedLeaf := [⟨⟨12538625637583062,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7933094490608018,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2389671427410499,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5173260032090545,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11194601773095296,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨32828340677140513,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩]
def t20883 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c21015 : Cut := ⟨21015,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-2152720621883098,0)]⟩
def f21015 : AnnotatedLeaf := [⟨⟨1129364867180166,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨10166394371548762,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15267052337320171,[0, 9, 8, 2, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3611727506141398,[0, 5, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29367639946400533,[0, 9, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨12515415009336902,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21015 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done .done))
def c21016 : Cut := ⟨21016,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(6799241983428195,10878787173485113),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4305441243766195,0)]⟩
def f21016 : AnnotatedLeaf := [⟨⟨6495611998710653,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3412530992391519,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨13760034930961604,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16658601731165112,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15452126446208525,[0, 9, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16278687938490520,[0, 9, 8, 5, 10, 1, 11, 3, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t21016 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c21435 : Cut := ⟨21435,[(2358079250676146,4716158501352293),(120262041784483484,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f21435 : AnnotatedLeaf := [⟨⟨13573236341426551,[0, 2, 3, 11, 6, 4]⟩,.terminal⟩,⟨⟨11186863424827105,[0, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3420892191894818,[0, 9, 8, 3, 1, 6, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1933368512671803,[0, 8, 3, 11, 4]⟩,.terminal⟩,⟨⟨35443107959264187,[0, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6500125607843469,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t21435 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c20447,c20595,c20703,c20851,c20883,c21015,c21016,c21435]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20447,t20447,c20447.box),(f20595,t20595,c20595.box),(f20703,t20703,c20703.box),(f20851,t20851,c20851.box),(f20883,t20883,c20883.box),(f21015,t21015,c21015.box),(f21016,t21016,c21016.box),(f21435,t21435,c21435.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20447 : FifthStrict.CornerKernel.rawCheck f20447 t20447 c20447.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20447 : StrictCut c20447 := physical c20447 f20447 t20447 check20447
theorem check20595 : FifthStrict.CornerKernel.rawCheck f20595 t20595 c20595.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20595 : StrictCut c20595 := physical c20595 f20595 t20595 check20595
theorem check20703 : FifthStrict.CornerKernel.rawCheck f20703 t20703 c20703.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20703 : StrictCut c20703 := physical c20703 f20703 t20703 check20703
theorem check20851 : FifthStrict.CornerKernel.rawCheck f20851 t20851 c20851.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20851 : StrictCut c20851 := physical c20851 f20851 t20851 check20851
theorem check20883 : FifthStrict.CornerKernel.rawCheck f20883 t20883 c20883.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20883 : StrictCut c20883 := physical c20883 f20883 t20883 check20883
theorem check21015 : FifthStrict.CornerKernel.rawCheck f21015 t21015 c21015.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21015 : StrictCut c21015 := physical c21015 f21015 t21015 check21015
theorem check21016 : FifthStrict.CornerKernel.rawCheck f21016 t21016 c21016.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21016 : StrictCut c21016 := physical c21016 f21016 t21016 check21016
theorem check21435 : FifthStrict.CornerKernel.rawCheck f21435 t21435 c21435.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21435 : StrictCut c21435 := physical c21435 f21435 t21435 check21435
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20447
  · exact area20595
  · exact area20703
  · exact area20851
  · exact area20883
  · exact area21015
  · exact area21016
  · exact area21435
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0420
