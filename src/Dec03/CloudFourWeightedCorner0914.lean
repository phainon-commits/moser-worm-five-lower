import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0914
def c30944 : Cut := ⟨30944,[(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(6458161865649291,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30944 : AnnotatedLeaf := [⟨⟨15737508457725511,[0, 2, 5, 12, 1, 4, 7, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨56320085580202424,[0, 2, 3, 12, 1, 4, 7, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30944 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))))) .done)
def c32328 : Cut := ⟨32328,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f32328 : AnnotatedLeaf := [⟨⟨36340759131366507,[9, 0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨35716834906561428,[9, 0, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32328 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done))) .done)
def c32851 : Cut := ⟨32851,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3767261088295421,-2388316528469804),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f32851 : AnnotatedLeaf := [⟨⟨50299512189322900,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21758081848605035,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t32851 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done))))
def c32976 : Cut := ⟨32976,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f32976 : AnnotatedLeaf := [⟨⟨55365789032121274,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16691805005806661,[2, 10, 1, 3, 4, 5, 12, 0, 6]⟩,(.cut 1 6 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t32976 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (2,1) (.branch (0,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done) .done) .done))
def c33155 : Cut := ⟨33155,[(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,679924198342819),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33155 : AnnotatedLeaf := [⟨⟨35577533598112870,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36480060439815065,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t33155 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done))) .done)
def c33453 : Cut := ⟨33453,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-4305441243766195,-2152720621883098),(-19037877553598949,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f33453 : AnnotatedLeaf := [⟨⟨34675232440795203,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨37382361597132732,[4, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t33453 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)) .done)
def c33458 : Cut := ⟨33458,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8591880179408647,-1077551422970995),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33458 : AnnotatedLeaf := [⟨⟨41613694631849867,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30443899406078068,[4, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t33458 : CornerProof.Search := (.branch (2,3) (.branch (0,3) (.branch (1,1) (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done) .done) .done)
def c33858 : Cut := ⟨33858,[(71921417145622478,73100456770960552),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33858 : AnnotatedLeaf := [⟨⟨24131725000970520,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨47925869036957415,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t33858 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,0) (.branch (1,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done) .done) .done)
def cuts : List Cut := [c30944,c32328,c32851,c32976,c33155,c33453,c33458,c33858]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30944,t30944,c30944.box),(f32328,t32328,c32328.box),(f32851,t32851,c32851.box),(f32976,t32976,c32976.box),(f33155,t33155,c33155.box),(f33453,t33453,c33453.box),(f33458,t33458,c33458.box),(f33858,t33858,c33858.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30944 : FifthStrict.CornerKernel.rawCheck f30944 t30944 c30944.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30944 : StrictCut c30944 := physical c30944 f30944 t30944 check30944
theorem check32328 : FifthStrict.CornerKernel.rawCheck f32328 t32328 c32328.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32328 : StrictCut c32328 := physical c32328 f32328 t32328 check32328
theorem check32851 : FifthStrict.CornerKernel.rawCheck f32851 t32851 c32851.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32851 : StrictCut c32851 := physical c32851 f32851 t32851 check32851
theorem check32976 : FifthStrict.CornerKernel.rawCheck f32976 t32976 c32976.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32976 : StrictCut c32976 := physical c32976 f32976 t32976 check32976
theorem check33155 : FifthStrict.CornerKernel.rawCheck f33155 t33155 c33155.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33155 : StrictCut c33155 := physical c33155 f33155 t33155 check33155
theorem check33453 : FifthStrict.CornerKernel.rawCheck f33453 t33453 c33453.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33453 : StrictCut c33453 := physical c33453 f33453 t33453 check33453
theorem check33458 : FifthStrict.CornerKernel.rawCheck f33458 t33458 c33458.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33458 : StrictCut c33458 := physical c33458 f33458 t33458 check33458
theorem check33858 : FifthStrict.CornerKernel.rawCheck f33858 t33858 c33858.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33858 : StrictCut c33858 := physical c33858 f33858 t33858 check33858
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30944
  · exact area32328
  · exact area32851
  · exact area32976
  · exact area33155
  · exact area33453
  · exact area33458
  · exact area33858
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0914
