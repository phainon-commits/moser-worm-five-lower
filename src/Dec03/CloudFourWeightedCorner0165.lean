import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0165
def c21225 : Cut := ⟨21225,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(10225422953944710,10763603109415485),(-15475838294563398,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,6223550265797143)]⟩
def f21225 : AnnotatedLeaf := [⟨⟨59403487891333,[9, 8, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5361339071498416,[7, 0, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31706397092498541,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25546499622970743,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9383954763068901,[7, 9, 1, 6, 4]⟩,.terminal⟩]
def t21225 : CornerProof.Search := (.branch (2,3) .done .done)
def c21228 : Cut := ⟨21228,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-14443067783983214,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f21228 : AnnotatedLeaf := [⟨⟨59403487891333,[9, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5361339071498416,[7, 0, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31706397092498541,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25546499622970743,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9383954763068901,[7, 9, 1, 6, 4]⟩,.terminal⟩]
def t21228 : CornerProof.Search := (.branch (2,3) .done .done)
def c21342 : Cut := ⟨21342,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(0,5439393586742556),(1174271449144344,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f21342 : AnnotatedLeaf := [⟨⟨602809403594116,[0, 9, 8, 3, 11, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨685859167346698,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨226148435206246,[0, 8, 5, 11, 4]⟩,.terminal⟩,⟨⟨17592032976494230,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨52950744055286643,[0, 2, 3, 11, 1, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩]
def t21342 : CornerProof.Search := (.branch (0,1) .done .done)
def c21344 : Cut := ⟨21344,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,14148475504056880),(9518938776799473,10878787173485113),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(864748774530365,8610882487532388),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f21344 : AnnotatedLeaf := [⟨⟨2123093923798526,[0, 8, 5, 11, 1, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨16801621194664406,[0, 8, 5, 11, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨34564344848263336,[0, 2, 3, 11, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13083871819698918,[0, 8, 3, 11, 4]⟩,.terminal⟩,⟨⟨5484662251502747,[0, 8, 3, 11, 1, 6, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t21344 : CornerProof.Search := (.branch (2,0) .done .done)
def c21443 : Cut := ⟨21443,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]⟩
def f21443 : AnnotatedLeaf := [⟨⟨18911400695449290,[2, 3, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9999613693607453,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5329797372917788,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨7078501801611734,[0, 9, 8, 5, 3, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨30738280474341669,[0, 8, 10, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t21443 : CornerProof.Search := (.branch (2,0) .done .done)
def c21530 : Cut := ⟨21530,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-679924198342820),(-1076360310941549,0)]⟩
def f21530 : AnnotatedLeaf := [⟨⟨12773073221578108,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9661409997234741,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11319293681263746,[2, 7, 1, 11, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14214865692905871,[2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24088951444945467,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t21530 : CornerProof.Search := (.branch (0,3) .done .done)
def c21539 : Cut := ⟨21539,[(61310060517579817,66026219018932111),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f21539 : AnnotatedLeaf := [⟨⟨2002583724788679,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12347453381835926,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2051913561033510,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨38805244571959667,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16850398798310151,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t21539 : CornerProof.Search := (.branch (1,3) .done .done)
def c21592 : Cut := ⟨21592,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-4574531321501583,-4305441243766195),(-339962099171410,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21592 : AnnotatedLeaf := [⟨⟨19593905779058259,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨871097047694009,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22655815828841575,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8914433163953258,[0, 9, 6, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20022342218380832,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t21592 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c21225,c21228,c21342,c21344,c21443,c21530,c21539,c21592]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21225,t21225,c21225.box),(f21228,t21228,c21228.box),(f21342,t21342,c21342.box),(f21344,t21344,c21344.box),(f21443,t21443,c21443.box),(f21530,t21530,c21530.box),(f21539,t21539,c21539.box),(f21592,t21592,c21592.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21225 : FifthStrict.CornerKernel.rawCheck f21225 t21225 c21225.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21225 : StrictCut c21225 := physical c21225 f21225 t21225 check21225
theorem check21228 : FifthStrict.CornerKernel.rawCheck f21228 t21228 c21228.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21228 : StrictCut c21228 := physical c21228 f21228 t21228 check21228
theorem check21342 : FifthStrict.CornerKernel.rawCheck f21342 t21342 c21342.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21342 : StrictCut c21342 := physical c21342 f21342 t21342 check21342
theorem check21344 : FifthStrict.CornerKernel.rawCheck f21344 t21344 c21344.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21344 : StrictCut c21344 := physical c21344 f21344 t21344 check21344
theorem check21443 : FifthStrict.CornerKernel.rawCheck f21443 t21443 c21443.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21443 : StrictCut c21443 := physical c21443 f21443 t21443 check21443
theorem check21530 : FifthStrict.CornerKernel.rawCheck f21530 t21530 c21530.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21530 : StrictCut c21530 := physical c21530 f21530 t21530 check21530
theorem check21539 : FifthStrict.CornerKernel.rawCheck f21539 t21539 c21539.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21539 : StrictCut c21539 := physical c21539 f21539 t21539 check21539
theorem check21592 : FifthStrict.CornerKernel.rawCheck f21592 t21592 c21592.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21592 : StrictCut c21592 := physical c21592 f21592 t21592 check21592
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21225
  · exact area21228
  · exact area21342
  · exact area21344
  · exact area21443
  · exact area21530
  · exact area21539
  · exact area21592
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0165
