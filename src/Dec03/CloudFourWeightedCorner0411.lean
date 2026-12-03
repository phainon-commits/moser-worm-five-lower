import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0411
def c7270 : Cut := ⟨7270,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-4079545190056918,-3399620991714099),(-4305441243766195,-3767261088295421),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f7270 : AnnotatedLeaf := [⟨⟨4469531733658086,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8444712631649343,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5640825402728813,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8081189131372213,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨13345324165838127,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32076010972681351,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t7270 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
theorem check7270 : FifthStrict.CornerKernel.rawCheck f7270 t7270 c7270.box = true := by decide +kernel
theorem area7270 : StrictCut c7270 := physical c7270 f7270 t7270 check7270
def c7530 : Cut := ⟨7530,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(18357953355256127,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f7530 : AnnotatedLeaf := [⟨⟨2202110986506919,[0, 6, 2, 7, 10, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10654027287889829,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4997082889605107,[0, 6, 2, 7, 3, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27140203050799930,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18802101214796769,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8262068608329378,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7530 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done .done))
theorem check7530 : FifthStrict.CornerKernel.rawCheck f7530 t7530 c7530.box = true := by decide +kernel
theorem area7530 : StrictCut c7530 := physical c7530 f7530 t7530 check7530
def c7655 : Cut := ⟨7655,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f7655 : AnnotatedLeaf := [⟨⟨2584425308453716,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5133935253796628,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18818577995125654,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6988602826336212,[2, 7, 1, 11, 3, 4, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨27941397775906181,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10590654878309541,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t7655 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
theorem check7655 : FifthStrict.CornerKernel.rawCheck f7655 t7655 c7655.box = true := by decide +kernel
theorem area7655 : StrictCut c7655 := physical c7655 f7655 t7655 check7655
def c7906 : Cut := ⟨7906,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7906 : AnnotatedLeaf := [⟨⟨25146578823138738,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7391803176457062,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8502527826052893,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14710011842452962,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13417752496197380,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨2888919873628897,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7906 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
theorem check7906 : FifthStrict.CornerKernel.rawCheck f7906 t7906 c7906.box = true := by decide +kernel
theorem area7906 : StrictCut c7906 := physical c7906 f7906 t7906 check7906
def c8468 : Cut := ⟨8468,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f8468 : AnnotatedLeaf := [⟨⟨14343418818441585,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3175155836517672,[2, 10, 1, 5, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31510090845781299,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨550205558559182,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11913471810079849,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10565251168548346,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t8468 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done .done))
theorem check8468 : FifthStrict.CornerKernel.rawCheck f8468 t8468 c8468.box = true := by decide +kernel
theorem area8468 : StrictCut c8468 := physical c8468 f8468 t8468 check8468
def c8663 : Cut := ⟨8663,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f8663 : AnnotatedLeaf := [⟨⟨1672099712241849,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3300645076458601,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8755570245250469,[0, 9, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19169516257497512,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25611205540976951,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13548557205502550,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t8663 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done .done) .done)
theorem check8663 : FifthStrict.CornerKernel.rawCheck f8663 t8663 c8663.box = true := by decide +kernel
theorem area8663 : StrictCut c8663 := physical c8663 f8663 t8663 check8663
def c8750 : Cut := ⟨8750,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8750 : AnnotatedLeaf := [⟨⟨14483368731637497,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9060516902355070,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8572484004475893,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23417065925810477,[2, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8047370340762392,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8476788132886605,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t8750 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
theorem check8750 : FifthStrict.CornerKernel.rawCheck f8750 t8750 c8750.box = true := by decide +kernel
theorem area8750 : StrictCut c8750 := physical c8750 f8750 t8750 check8750
def c9146 : Cut := ⟨9146,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f9146 : AnnotatedLeaf := [⟨⟨9563450301874973,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29432870256886195,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3337868588386714,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15394233357545820,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9425847535033077,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4903323998201153,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)))⟩]
def t9146 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
theorem check9146 : FifthStrict.CornerKernel.rawCheck f9146 t9146 c9146.box = true := by decide +kernel
theorem area9146 : StrictCut c9146 := physical c9146 f9146 t9146 check9146
def cuts : List Cut := [c7270,c7530,c7655,c7906,c8468,c8663,c8750,c9146]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7270
  · exact area7530
  · exact area7655
  · exact area7906
  · exact area8468
  · exact area8663
  · exact area8750
  · exact area9146
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0411
