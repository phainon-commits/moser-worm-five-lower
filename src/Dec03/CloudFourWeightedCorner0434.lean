import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0434
def c16858 : Cut := ⟨16858,[(0,9432317002704587),(431528502873734856,435065621749749076),(0,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,0),(78176004347688,6458161865649291)]⟩
def f16858 : AnnotatedLeaf := [⟨⟨3071954157806218,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13776484729155256,[0, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨3970264548494973,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20707612098724078,[8, 9, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9901064403450792,[0, 6, 1, 11, 7, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2200571401752134,[8, 0, 6, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18429642698544481,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16858 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c17177 : Cut := ⟨17177,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f17177 : AnnotatedLeaf := [⟨⟨21970637505583941,[9, 2, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8267406354932738,[9, 2, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5539386474376494,[9, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6252203830203339,[9, 2, 5, 1, 6, 4, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11896560276857150,[9, 8, 10, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4671869102100486,[9, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13459530493873785,[2, 3, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t17177 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c18278 : Cut := ⟨18278,[(58951981266903670,60131020892241743),(327183496031315362,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18278 : AnnotatedLeaf := [⟨⟨721795298263793,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11111701157367621,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨323361767571165,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4610000874923216,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34569372090421553,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4840211556989288,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15881151292391297,[2, 1, 4, 12, 0]⟩,.terminal⟩]
def t18278 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c18308 : Cut := ⟨18308,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f18308 : AnnotatedLeaf := [⟨⟨11165209912832789,[5, 0, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨20827202865664708,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11751108624688112,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2050872472914850,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6662400901384077,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10623557157790139,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8977242102653257,[0, 9, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t18308 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done .done) .done)
def c18325 : Cut := ⟨18325,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-2690900777353873,-2152720621883098),(-5439393586742557,-1359848396685640),(-5381801554707744,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f18325 : AnnotatedLeaf := [⟨⟨4482405183120932,[2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3431981066404613,[2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8862837989981496,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨158592423409204,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4398784074622173,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24436003828293577,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26286989472095938,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t18325 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c18996 : Cut := ⟨18996,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]⟩
def f18996 : AnnotatedLeaf := [⟨⟨7553864027651552,[0, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15908433698377928,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨615200788970859,[0, 9, 5, 10, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22257771453671905,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨797259344521325,[2, 10, 1, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨15807032162276127,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9118032562458236,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18996 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c19291 : Cut := ⟨19291,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-5439393586742557,-1359848396685640),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f19291 : AnnotatedLeaf := [⟨⟨6029055506446510,[2, 7, 10, 1, 11, 5, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2375297738839783,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9246544894406244,[2, 10, 1, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3228609243814073,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17425794034970536,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5913917703352255,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨27838374916098531,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19291 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c20265 : Cut := ⟨20265,[(61310060517579817,62489100142917890),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f20265 : AnnotatedLeaf := [⟨⟨13191408267090576,[0, 9, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7105229325229459,[8, 1, 11, 4, 12, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5766069854081570,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14004486701851086,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24507370653727687,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨675000952627169,[0, 9, 7, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6808028283320385,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20265 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
def cuts : List Cut := [c16858,c17177,c18278,c18308,c18325,c18996,c19291,c20265]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16858,t16858,c16858.box),(f17177,t17177,c17177.box),(f18278,t18278,c18278.box),(f18308,t18308,c18308.box),(f18325,t18325,c18325.box),(f18996,t18996,c18996.box),(f19291,t19291,c19291.box),(f20265,t20265,c20265.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16858 : FifthStrict.CornerKernel.rawCheck f16858 t16858 c16858.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16858 : StrictCut c16858 := physical c16858 f16858 t16858 check16858
theorem check17177 : FifthStrict.CornerKernel.rawCheck f17177 t17177 c17177.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17177 : StrictCut c17177 := physical c17177 f17177 t17177 check17177
theorem check18278 : FifthStrict.CornerKernel.rawCheck f18278 t18278 c18278.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18278 : StrictCut c18278 := physical c18278 f18278 t18278 check18278
theorem check18308 : FifthStrict.CornerKernel.rawCheck f18308 t18308 c18308.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18308 : StrictCut c18308 := physical c18308 f18308 t18308 check18308
theorem check18325 : FifthStrict.CornerKernel.rawCheck f18325 t18325 c18325.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18325 : StrictCut c18325 := physical c18325 f18325 t18325 check18325
theorem check18996 : FifthStrict.CornerKernel.rawCheck f18996 t18996 c18996.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18996 : StrictCut c18996 := physical c18996 f18996 t18996 check18996
theorem check19291 : FifthStrict.CornerKernel.rawCheck f19291 t19291 c19291.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19291 : StrictCut c19291 := physical c19291 f19291 t19291 check19291
theorem check20265 : FifthStrict.CornerKernel.rawCheck f20265 t20265 c20265.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20265 : StrictCut c20265 := physical c20265 f20265 t20265 check20265
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16858
  · exact area17177
  · exact area18278
  · exact area18308
  · exact area18325
  · exact area18996
  · exact area19291
  · exact area20265
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0434
