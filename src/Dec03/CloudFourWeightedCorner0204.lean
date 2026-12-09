import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0204
def c19265 : Cut := ⟨19265,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f19265 : AnnotatedLeaf := [⟨⟨15509317910078082,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5992220384950262,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1983330656237685,[4, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9593663618709512,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9277670748611680,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29701390719340712,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19265 : CornerProof.Search := (.branch (1,3) .done .done)
def c19419 : Cut := ⟨19419,[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19419 : AnnotatedLeaf := [⟨⟨17715071335906025,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨7610858046159581,[0, 9, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8546905071801903,[7, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨15561626102857282,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18740914877913750,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3882218603289392,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t19419 : CornerProof.Search := (.branch (0,3) .done .done)
def c19424 : Cut := ⟨19424,[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19424 : AnnotatedLeaf := [⟨⟨17715071335906025,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨7610858046159581,[0, 9, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8546905071801903,[7, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨15561626102857282,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18740914877913750,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3882218603289392,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t19424 : CornerProof.Search := (.branch (0,3) .done .done)
def c19523 : Cut := ⟨19523,[(62489100142917890,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4141494364659220,0)]⟩
def f19523 : AnnotatedLeaf := [⟨⟨2880205012033168,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7354516037673414,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12971784083528972,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12654206162535087,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12516484716835810,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨23680398025321481,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t19523 : CornerProof.Search := (.branch (1,0) .done .done)
def c19866 : Cut := ⟨19866,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f19866 : AnnotatedLeaf := [⟨⟨4893753452676223,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5384524395013653,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12440144163523456,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26777504465859346,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12440302762287934,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10121364798567321,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t19866 : CornerProof.Search := (.branch (1,3) .done .done)
def c20033 : Cut := ⟨20033,[(63078619955586927,63668139768255964),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20033 : AnnotatedLeaf := [⟨⟨9368443573318703,[0, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12857826511767464,[0, 2, 10, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨913964399488646,[0, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨32557229672122738,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1447041364092060,[2, 10, 3, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14913088517138323,[0, 9, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20033 : CornerProof.Search := (.branch (1,0) .done .done)
def c20075 : Cut := ⟨20075,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]⟩
def f20075 : AnnotatedLeaf := [⟨⟨594345663316419,[0, 2, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3917360659556125,[0, 8, 2, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25486361507908193,[0, 11, 5, 12, 1, 7]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨324387795976033,[0, 11, 5, 3, 7, 10]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1052178575015954,[0, 11, 8, 5, 1, 4, 10]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨40682959836155209,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t20075 : CornerProof.Search := (.branch (1,0) .done .done)
def c20209 : Cut := ⟨20209,[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20209 : AnnotatedLeaf := [⟨⟨2585053861677030,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨3041156598030017,[9, 1, 6, 4, 7, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨9429531398041141,[4, 0, 9, 2, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14740020212750037,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10289582665098529,[9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31972249302331179,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t20209 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c19265,c19419,c19424,c19523,c19866,c20033,c20075,c20209]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19265,t19265,c19265.box),(f19419,t19419,c19419.box),(f19424,t19424,c19424.box),(f19523,t19523,c19523.box),(f19866,t19866,c19866.box),(f20033,t20033,c20033.box),(f20075,t20075,c20075.box),(f20209,t20209,c20209.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19265 : FifthStrict.CornerKernel.rawCheck f19265 t19265 c19265.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19265 : StrictCut c19265 := physical c19265 f19265 t19265 check19265
theorem check19419 : FifthStrict.CornerKernel.rawCheck f19419 t19419 c19419.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19419 : StrictCut c19419 := physical c19419 f19419 t19419 check19419
theorem check19424 : FifthStrict.CornerKernel.rawCheck f19424 t19424 c19424.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19424 : StrictCut c19424 := physical c19424 f19424 t19424 check19424
theorem check19523 : FifthStrict.CornerKernel.rawCheck f19523 t19523 c19523.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19523 : StrictCut c19523 := physical c19523 f19523 t19523 check19523
theorem check19866 : FifthStrict.CornerKernel.rawCheck f19866 t19866 c19866.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19866 : StrictCut c19866 := physical c19866 f19866 t19866 check19866
theorem check20033 : FifthStrict.CornerKernel.rawCheck f20033 t20033 c20033.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20033 : StrictCut c20033 := physical c20033 f20033 t20033 check20033
theorem check20075 : FifthStrict.CornerKernel.rawCheck f20075 t20075 c20075.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20075 : StrictCut c20075 := physical c20075 f20075 t20075 check20075
theorem check20209 : FifthStrict.CornerKernel.rawCheck f20209 t20209 c20209.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20209 : StrictCut c20209 := physical c20209 f20209 t20209 check20209
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19265
  · exact area19419
  · exact area19424
  · exact area19523
  · exact area19866
  · exact area20033
  · exact area20075
  · exact area20209
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0204
