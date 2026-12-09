import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0299
def c33496 : Cut := ⟨33496,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-11898673470999344),(-9687242798473938,-9149062643003164),(-13598483966856393,-12918559768513574),(-10763603109415486,-10225422953944712),(-3399620991714099,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33496 : AnnotatedLeaf := [⟨⟨14508197818479730,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41530419934732823,[6, 2, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16018976284715381,[6, 2, 7, 1, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t33496 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c33507 : Cut := ⟨33507,[(71921417145622478,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-17338067057741901),(-10763603109415486,-9687242798473938),(-17338067057741901,-16998104958570491),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33507 : AnnotatedLeaf := [⟨⟨47668944658996233,[4, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12622272254470110,[4, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11766377124461591,[4, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t33507 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c33559 : Cut := ⟨33559,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]⟩
def f33559 : AnnotatedLeaf := [⟨⟨12414210203083642,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18802669533040947,[2, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40840714301803346,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t33559 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c33660 : Cut := ⟨33660,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33660 : AnnotatedLeaf := [⟨⟨20321523711523988,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨28071658062146997,[0, 9, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23664412264256949,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33660 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c33689 : Cut := ⟨33689,[(70742377520284405,75458536021636699),(340889831675870465,341331971535372243),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7265432098855454,-6996342021120067),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,679924198342819),(-2152720621883098,0)]⟩
def f33689 : AnnotatedLeaf := [⟨⟨3511565292312584,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨52400389606081123,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16145639139534227,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33689 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c33711 : Cut := ⟨33711,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33711 : AnnotatedLeaf := [⟨⟨9726993442282553,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48013461311521198,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14317139284124183,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t33711 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c33723 : Cut := ⟨33723,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-5919981710178518,-5381801554707744),(-3399620991714099,-2719696793371279),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33723 : AnnotatedLeaf := [⟨⟨19371402521357964,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨34460767461256945,[2, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18225424055313026,[0, 6, 2, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33723 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def c33797 : Cut := ⟨33797,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33797 : AnnotatedLeaf := [⟨⟨7651273485679519,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21512513005375778,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42893807546872638,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33797 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c33496,c33507,c33559,c33660,c33689,c33711,c33723,c33797]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33496,t33496,c33496.box),(f33507,t33507,c33507.box),(f33559,t33559,c33559.box),(f33660,t33660,c33660.box),(f33689,t33689,c33689.box),(f33711,t33711,c33711.box),(f33723,t33723,c33723.box),(f33797,t33797,c33797.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33496 : FifthStrict.CornerKernel.rawCheck f33496 t33496 c33496.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33496 : StrictCut c33496 := physical c33496 f33496 t33496 check33496
theorem check33507 : FifthStrict.CornerKernel.rawCheck f33507 t33507 c33507.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33507 : StrictCut c33507 := physical c33507 f33507 t33507 check33507
theorem check33559 : FifthStrict.CornerKernel.rawCheck f33559 t33559 c33559.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33559 : StrictCut c33559 := physical c33559 f33559 t33559 check33559
theorem check33660 : FifthStrict.CornerKernel.rawCheck f33660 t33660 c33660.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33660 : StrictCut c33660 := physical c33660 f33660 t33660 check33660
theorem check33689 : FifthStrict.CornerKernel.rawCheck f33689 t33689 c33689.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33689 : StrictCut c33689 := physical c33689 f33689 t33689 check33689
theorem check33711 : FifthStrict.CornerKernel.rawCheck f33711 t33711 c33711.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33711 : StrictCut c33711 := physical c33711 f33711 t33711 check33711
theorem check33723 : FifthStrict.CornerKernel.rawCheck f33723 t33723 c33723.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33723 : StrictCut c33723 := physical c33723 f33723 t33723 check33723
theorem check33797 : FifthStrict.CornerKernel.rawCheck f33797 t33797 c33797.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33797 : StrictCut c33797 := physical c33797 f33797 t33797 check33797
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33496
  · exact area33507
  · exact area33559
  · exact area33660
  · exact area33689
  · exact area33711
  · exact area33723
  · exact area33797
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0299
