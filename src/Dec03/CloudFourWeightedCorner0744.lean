import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0744
def c19842 : Cut := ⟨19842,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19842 : AnnotatedLeaf := [⟨⟨21752085287686793,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1993930976839011,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7231305406146307,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13444866471797160,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27635405895458663,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19842 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c19895 : Cut := ⟨19895,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19895 : AnnotatedLeaf := [⟨⟨13005756585992632,[0, 6, 2, 7, 3, 8, 4, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨32005767172348719,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6524984265832565,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5270550831736820,[0, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15250535182017197,[0, 9, 6, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19895 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done)))
def c20002 : Cut := ⟨20002,[(61310060517579817,62489100142917890),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f20002 : AnnotatedLeaf := [⟨⟨13424515461685810,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27941631863087813,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9436315629949343,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4438757448453961,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16816373634751006,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20002 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))))
def c20006 : Cut := ⟨20006,[(61310060517579817,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f20006 : AnnotatedLeaf := [⟨⟨3909479360208227,[0, 9, 2, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8475927260810633,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24284187052509353,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33251539394496094,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2136460969903626,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t20006 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done))
def c20081 : Cut := ⟨20081,[(61310060517579817,66026219018932111),(148558992792597245,162707468296654125),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-10878787173485114),(-17149264947399456,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f20081 : AnnotatedLeaf := [⟨⟨15208086902810047,[8, 10, 1, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2820486560398295,[4, 9, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8754725586133157,[4, 7, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23435505536182377,[0, 8, 5, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21838789452404058,[4, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t20081 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)))
def c20130 : Cut := ⟨20130,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-2719696793371279,0),(2152720621883097,4305441243766194),(-8159090380113836,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20130 : AnnotatedLeaf := [⟨⟨16728719950388383,[0, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19769613105854862,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6461350912127276,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12876163499249290,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16221746570308122,[9, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20130 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) .done .done))))
def c20324 : Cut := ⟨20324,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f20324 : AnnotatedLeaf := [⟨⟨10466183948872057,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7618307360231222,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7090979510768124,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28042859235883422,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18839263982173108,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20324 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (1,2) (.branch (0,3) .done .done) .done)))
def c20396 : Cut := ⟨20396,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f20396 : AnnotatedLeaf := [⟨⟨11898727409000008,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10767757816940282,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4748713338072010,[2, 7, 1, 4, 12, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨22882951138563086,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21759444335352549,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20396 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
def cuts : List Cut := [c19842,c19895,c20002,c20006,c20081,c20130,c20324,c20396]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19842,t19842,c19842.box),(f19895,t19895,c19895.box),(f20002,t20002,c20002.box),(f20006,t20006,c20006.box),(f20081,t20081,c20081.box),(f20130,t20130,c20130.box),(f20324,t20324,c20324.box),(f20396,t20396,c20396.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19842 : FifthStrict.CornerKernel.rawCheck f19842 t19842 c19842.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19842 : StrictCut c19842 := physical c19842 f19842 t19842 check19842
theorem check19895 : FifthStrict.CornerKernel.rawCheck f19895 t19895 c19895.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19895 : StrictCut c19895 := physical c19895 f19895 t19895 check19895
theorem check20002 : FifthStrict.CornerKernel.rawCheck f20002 t20002 c20002.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20002 : StrictCut c20002 := physical c20002 f20002 t20002 check20002
theorem check20006 : FifthStrict.CornerKernel.rawCheck f20006 t20006 c20006.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20006 : StrictCut c20006 := physical c20006 f20006 t20006 check20006
theorem check20081 : FifthStrict.CornerKernel.rawCheck f20081 t20081 c20081.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20081 : StrictCut c20081 := physical c20081 f20081 t20081 check20081
theorem check20130 : FifthStrict.CornerKernel.rawCheck f20130 t20130 c20130.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20130 : StrictCut c20130 := physical c20130 f20130 t20130 check20130
theorem check20324 : FifthStrict.CornerKernel.rawCheck f20324 t20324 c20324.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20324 : StrictCut c20324 := physical c20324 f20324 t20324 check20324
theorem check20396 : FifthStrict.CornerKernel.rawCheck f20396 t20396 c20396.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20396 : StrictCut c20396 := physical c20396 f20396 t20396 check20396
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19842
  · exact area19895
  · exact area20002
  · exact area20006
  · exact area20081
  · exact area20130
  · exact area20324
  · exact area20396
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0744
