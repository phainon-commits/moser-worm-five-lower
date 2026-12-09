import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0219
def c18997 : Cut := ⟨18997,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(3399620991714097,3739583090885507),(-2690900777353873,-2152720621883098)]⟩
def f18997 : AnnotatedLeaf := [⟨⟨7553864027651552,[0, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15908433698377928,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨615200788970859,[0, 9, 5, 10, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22257771453671905,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨797259344521325,[2, 10, 1, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨15807032162276127,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9118032562458236,[0, 9, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18997 : CornerProof.Search := (.branch (1,0) .done .done)
def c19182 : Cut := ⟨19182,[(56593902016227524,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,9518938776799473),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f19182 : AnnotatedLeaf := [⟨⟨40950979210100,[0, 9, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨34230031297388111,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11673978752490,[0, 9, 7, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30364421609236,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6341596529559550,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17991492265028455,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13411484566379991,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19182 : CornerProof.Search := (.branch (0,3) .done .done)
def c19288 : Cut := ⟨19288,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-4419507289228328,-4079545190056918),(-1883630544147711,-1614540466412324),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f19288 : AnnotatedLeaf := [⟨⟨10497773411139759,[2, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3457610580052006,[2, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨1345038217894000,[0, 9, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10652995484547804,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25726031885423743,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7606347953742399,[0, 9, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨12771796505128221,[2, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t19288 : CornerProof.Search := (.branch (0,3) .done .done)
def c19341 : Cut := ⟨19341,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19341 : AnnotatedLeaf := [⟨⟨3325588385769994,[4, 0, 7, 1, 11]⟩,.terminal⟩,⟨⟨13559735342390730,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6691522394862231,[0, 2, 7, 1, 5, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨516991331196554,[5, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨18992307231273144,[5, 9, 7, 1, 8]⟩,.terminal⟩,⟨⟨15735225945641540,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13236223406793740,[0, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t19341 : CornerProof.Search := (.branch (1,0) .done .done)
def c19670 : Cut := ⟨19670,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f19670 : AnnotatedLeaf := [⟨⟨296165214291980,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨117428153720750,[0, 6, 2, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1922486016465593,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9275990581691497,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12867024663646405,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20415123860048277,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27163375548063429,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19670 : CornerProof.Search := (.branch (1,3) .done .done)
def c19671 : Cut := ⟨19671,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f19671 : AnnotatedLeaf := [⟨⟨296165214291980,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨117428153720750,[0, 6, 2, 1, 11, 12, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1922486016465593,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨9275990581691497,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12867024663646405,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20415123860048277,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27163375548063429,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19671 : CornerProof.Search := (.branch (1,3) .done .done)
def c19723 : Cut := ⟨19723,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f19723 : AnnotatedLeaf := [⟨⟨2026012528888159,[6, 2, 7, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨612941565996845,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24034418546062472,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19904441511076281,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1162773217700939,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12382129141029510,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11934877527173727,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19723 : CornerProof.Search := (.branch (1,0) .done .done)
def c20190 : Cut := ⟨20190,[(0,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(0,679924198342819),(8610882487532388,10763603109415485),(-4419507289228328,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f20190 : AnnotatedLeaf := [⟨⟨8058651749742564,[9, 2, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16372896397223677,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨138430780654985,[9, 2, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨14206210941558436,[7, 12, 0, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8888091726733593,[9, 10, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨17848758421030306,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨6544554020984372,[7, 12, 0, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t20190 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c18997,c19182,c19288,c19341,c19670,c19671,c19723,c20190]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18997,t18997,c18997.box),(f19182,t19182,c19182.box),(f19288,t19288,c19288.box),(f19341,t19341,c19341.box),(f19670,t19670,c19670.box),(f19671,t19671,c19671.box),(f19723,t19723,c19723.box),(f20190,t20190,c20190.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18997 : FifthStrict.CornerKernel.rawCheck f18997 t18997 c18997.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18997 : StrictCut c18997 := physical c18997 f18997 t18997 check18997
theorem check19182 : FifthStrict.CornerKernel.rawCheck f19182 t19182 c19182.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19182 : StrictCut c19182 := physical c19182 f19182 t19182 check19182
theorem check19288 : FifthStrict.CornerKernel.rawCheck f19288 t19288 c19288.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19288 : StrictCut c19288 := physical c19288 f19288 t19288 check19288
theorem check19341 : FifthStrict.CornerKernel.rawCheck f19341 t19341 c19341.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19341 : StrictCut c19341 := physical c19341 f19341 t19341 check19341
theorem check19670 : FifthStrict.CornerKernel.rawCheck f19670 t19670 c19670.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19670 : StrictCut c19670 := physical c19670 f19670 t19670 check19670
theorem check19671 : FifthStrict.CornerKernel.rawCheck f19671 t19671 c19671.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19671 : StrictCut c19671 := physical c19671 f19671 t19671 check19671
theorem check19723 : FifthStrict.CornerKernel.rawCheck f19723 t19723 c19723.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19723 : StrictCut c19723 := physical c19723 f19723 t19723 check19723
theorem check20190 : FifthStrict.CornerKernel.rawCheck f20190 t20190 c20190.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20190 : StrictCut c20190 := physical c20190 f20190 t20190 check20190
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18997
  · exact area19182
  · exact area19288
  · exact area19341
  · exact area19670
  · exact area19671
  · exact area19723
  · exact area20190
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0219
