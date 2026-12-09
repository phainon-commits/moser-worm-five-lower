import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0207
def c5023 : Cut := ⟨5023,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5023 : AnnotatedLeaf := [⟨⟨21925050203219712,[2, 1, 8, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨50132543834708224,[2, 1, 3, 4, 0, 9, 6]⟩,.terminal⟩]
def t5023 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)) .done))
def c5594 : Cut := ⟨5594,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-9356553926187256),(-1359848396685640,0),(-4070695616789135,-2152720621883098)]⟩
def f5594 : AnnotatedLeaf := [⟨⟨3042069282427648,[6, 2, 10, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨69015524755500288,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩]
def t5594 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) .done .done))))))
def c5619 : Cut := ⟨5619,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5619 : AnnotatedLeaf := [⟨⟨22777245011231232,[0, 9, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨49280349026696704,[0, 9, 6, 2, 1, 4]⟩,.terminal⟩]
def t5619 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done) .done)))
def c5793 : Cut := ⟨5793,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8906767541898749),(-2719696793371279,-1359848396685640),(-4305441243766195,-2448261961525897)]⟩
def f5793 : AnnotatedLeaf := [⟨⟨5949601912657152,[2, 1, 11, 5, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨66107992125270784,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩]
def t5793 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done)))
def c6627 : Cut := ⟨6627,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6627 : AnnotatedLeaf := [⟨⟨46926615091136512,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨25130978946791424,[7, 1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩]
def t6627 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))) .done))
def c12892 : Cut := ⟨12892,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f12892 : AnnotatedLeaf := [⟨⟨20989201828656640,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨51068392209271296,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t12892 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)) .done))
def c13340 : Cut := ⟨13340,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13340 : AnnotatedLeaf := [⟨⟨39051475804673536,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨33006118233254400,[5, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩]
def t13340 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (2,0) .done .done)))) .done))
def c16381 : Cut := ⟨16381,[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10667290208648451,-8610882487532389),(12918559768513571,13598483966856391),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16381 : AnnotatedLeaf := [⟨⟨54125659387908608,[0, 2, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨17931934650019328,[2, 7, 3, 11, 5, 12, 0]⟩,.terminal⟩]
def t16381 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))) .done)
def cuts : List Cut := [c5023,c5594,c5619,c5793,c6627,c12892,c13340,c16381]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5023,t5023,c5023.box),(f5594,t5594,c5594.box),(f5619,t5619,c5619.box),(f5793,t5793,c5793.box),(f6627,t6627,c6627.box),(f12892,t12892,c12892.box),(f13340,t13340,c13340.box),(f16381,t16381,c16381.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5023 : FifthStrict.CornerKernel.rawCheck f5023 t5023 c5023.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5023 : StrictCut c5023 := physical c5023 f5023 t5023 check5023
theorem check5594 : FifthStrict.CornerKernel.rawCheck f5594 t5594 c5594.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5594 : StrictCut c5594 := physical c5594 f5594 t5594 check5594
theorem check5619 : FifthStrict.CornerKernel.rawCheck f5619 t5619 c5619.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5619 : StrictCut c5619 := physical c5619 f5619 t5619 check5619
theorem check5793 : FifthStrict.CornerKernel.rawCheck f5793 t5793 c5793.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5793 : StrictCut c5793 := physical c5793 f5793 t5793 check5793
theorem check6627 : FifthStrict.CornerKernel.rawCheck f6627 t6627 c6627.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6627 : StrictCut c6627 := physical c6627 f6627 t6627 check6627
theorem check12892 : FifthStrict.CornerKernel.rawCheck f12892 t12892 c12892.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12892 : StrictCut c12892 := physical c12892 f12892 t12892 check12892
theorem check13340 : FifthStrict.CornerKernel.rawCheck f13340 t13340 c13340.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13340 : StrictCut c13340 := physical c13340 f13340 t13340 check13340
theorem check16381 : FifthStrict.CornerKernel.rawCheck f16381 t16381 c16381.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16381 : StrictCut c16381 := physical c16381 f16381 t16381 check16381
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5023
  · exact area5594
  · exact area5619
  · exact area5793
  · exact area6627
  · exact area12892
  · exact area13340
  · exact area16381
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0207
