import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0662
def c32961 : Cut := ⟨32961,[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f32961 : AnnotatedLeaf := [⟨⟨31484895435132870,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40572698602795065,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t32961 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (0,3) .done .done))))
def c33680 : Cut := ⟨33680,[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-199350216209689)]⟩
def f33680 : AnnotatedLeaf := [⟨⟨23767211933754466,[2, 7, 10, 1, 5, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨48290382104173469,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t33680 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done) .done)
def c33725 : Cut := ⟨33725,[(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33725 : AnnotatedLeaf := [⟨⟨33603985985244932,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨38453608052683003,[2, 7, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33725 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)
def c33871 : Cut := ⟨33871,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-11301783264886261,-10763603109415486),(679924198342819,2039772595028458),(-3229080932824647,-2152720621883098)]⟩
def f33871 : AnnotatedLeaf := [⟨⟨43846081265010169,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28211512772917766,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33871 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (2,0) .done .done) .done) .done))
def c33902 : Cut := ⟨33902,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-1076360310941549,0)]⟩
def f33902 : AnnotatedLeaf := [⟨⟨12067808379783457,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨59989785658144478,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33902 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done))
def c33979 : Cut := ⟨33979,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12375270639553517,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098)]⟩
def f33979 : AnnotatedLeaf := [⟨⟨44352516159197158,[0, 6, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27705077878730777,[0, 2, 7, 10, 11, 1, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33979 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done)
def c33980 : Cut := ⟨33980,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f33980 : AnnotatedLeaf := [⟨⟨41004825256051945,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31052768781875990,[0, 2, 10, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33980 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done)
def c34016 : Cut := ⟨34016,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]⟩
def f34016 : AnnotatedLeaf := [⟨⟨26506681402987346,[0, 9, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨45550912634940589,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t34016 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done))
def cuts : List Cut := [c32961,c33680,c33725,c33871,c33902,c33979,c33980,c34016]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32961,t32961,c32961.box),(f33680,t33680,c33680.box),(f33725,t33725,c33725.box),(f33871,t33871,c33871.box),(f33902,t33902,c33902.box),(f33979,t33979,c33979.box),(f33980,t33980,c33980.box),(f34016,t34016,c34016.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32961 : FifthStrict.CornerKernel.rawCheck f32961 t32961 c32961.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32961 : StrictCut c32961 := physical c32961 f32961 t32961 check32961
theorem check33680 : FifthStrict.CornerKernel.rawCheck f33680 t33680 c33680.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33680 : StrictCut c33680 := physical c33680 f33680 t33680 check33680
theorem check33725 : FifthStrict.CornerKernel.rawCheck f33725 t33725 c33725.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33725 : StrictCut c33725 := physical c33725 f33725 t33725 check33725
theorem check33871 : FifthStrict.CornerKernel.rawCheck f33871 t33871 c33871.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33871 : StrictCut c33871 := physical c33871 f33871 t33871 check33871
theorem check33902 : FifthStrict.CornerKernel.rawCheck f33902 t33902 c33902.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33902 : StrictCut c33902 := physical c33902 f33902 t33902 check33902
theorem check33979 : FifthStrict.CornerKernel.rawCheck f33979 t33979 c33979.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33979 : StrictCut c33979 := physical c33979 f33979 t33979 check33979
theorem check33980 : FifthStrict.CornerKernel.rawCheck f33980 t33980 c33980.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33980 : StrictCut c33980 := physical c33980 f33980 t33980 check33980
theorem check34016 : FifthStrict.CornerKernel.rawCheck f34016 t34016 c34016.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34016 : StrictCut c34016 := physical c34016 f34016 t34016 check34016
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32961
  · exact area33680
  · exact area33725
  · exact area33871
  · exact area33902
  · exact area33979
  · exact area33980
  · exact area34016
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0662
