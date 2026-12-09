import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0567
def c8326 : Cut := ⟨8326,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8326 : AnnotatedLeaf := [⟨⟨29987439912120896,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22669909668372863,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3827459227333803,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13235247183745937,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2337538046354434,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8326 : CornerProof.Search := (.branch (1,1) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)
def c8352 : Cut := ⟨8352,[(61310060517579817,62489100142917890),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8352 : AnnotatedLeaf := [⟨⟨32291558687458415,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11466865134623790,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13365454548961987,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7615247946518808,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7318467720364933,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8352 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
def c8425 : Cut := ⟨8425,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8425 : AnnotatedLeaf := [⟨⟨4561709897621630,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8252712722377087,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5617450135395691,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36077947071511674,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17547774211021851,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8425 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c8432 : Cut := ⟨8432,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8432 : AnnotatedLeaf := [⟨⟨4561709897621630,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8252712722377087,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5617450135395691,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨36077947071511674,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17547774211021851,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8432 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c8564 : Cut := ⟨8564,[(66026219018932111,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8564 : AnnotatedLeaf := [⟨⟨20906611198985633,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3889470479553369,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16048924805910807,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15321221793020424,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15891365760457701,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t8564 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c8768 : Cut := ⟨8768,[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f8768 : AnnotatedLeaf := [⟨⟨14510570963279402,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15651128032127130,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5569637538281285,[2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25286799345027639,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11039458159212477,[2, 7, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t8768 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)
def c8770 : Cut := ⟨8770,[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f8770 : AnnotatedLeaf := [⟨⟨14510570963279402,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15651128032127130,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5569637538281285,[2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25286799345027639,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11039458159212477,[2, 7, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t8770 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)
def c8967 : Cut := ⟨8967,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f8967 : AnnotatedLeaf := [⟨⟨10954666835471334,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5776560286841498,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8838942674153260,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25858197546375341,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20629226695086501,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t8967 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)
def cuts : List Cut := [c8326,c8352,c8425,c8432,c8564,c8768,c8770,c8967]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8326,t8326,c8326.box),(f8352,t8352,c8352.box),(f8425,t8425,c8425.box),(f8432,t8432,c8432.box),(f8564,t8564,c8564.box),(f8768,t8768,c8768.box),(f8770,t8770,c8770.box),(f8967,t8967,c8967.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8326 : FifthStrict.CornerKernel.rawCheck f8326 t8326 c8326.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8326 : StrictCut c8326 := physical c8326 f8326 t8326 check8326
theorem check8352 : FifthStrict.CornerKernel.rawCheck f8352 t8352 c8352.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8352 : StrictCut c8352 := physical c8352 f8352 t8352 check8352
theorem check8425 : FifthStrict.CornerKernel.rawCheck f8425 t8425 c8425.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8425 : StrictCut c8425 := physical c8425 f8425 t8425 check8425
theorem check8432 : FifthStrict.CornerKernel.rawCheck f8432 t8432 c8432.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8432 : StrictCut c8432 := physical c8432 f8432 t8432 check8432
theorem check8564 : FifthStrict.CornerKernel.rawCheck f8564 t8564 c8564.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8564 : StrictCut c8564 := physical c8564 f8564 t8564 check8564
theorem check8768 : FifthStrict.CornerKernel.rawCheck f8768 t8768 c8768.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8768 : StrictCut c8768 := physical c8768 f8768 t8768 check8768
theorem check8770 : FifthStrict.CornerKernel.rawCheck f8770 t8770 c8770.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8770 : StrictCut c8770 := physical c8770 f8770 t8770 check8770
theorem check8967 : FifthStrict.CornerKernel.rawCheck f8967 t8967 c8967.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8967 : StrictCut c8967 := physical c8967 f8967 t8967 check8967
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8326
  · exact area8352
  · exact area8425
  · exact area8432
  · exact area8564
  · exact area8768
  · exact area8770
  · exact area8967
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0567
