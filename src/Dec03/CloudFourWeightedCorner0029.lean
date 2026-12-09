import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0029
def c32735 : Cut := ⟨32735,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f32735 : AnnotatedLeaf := [⟨⟨702868218990022,[2, 5, 12, 1, 4, 7, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨71354725818937913,[2, 5, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t32735 : CornerProof.Search := (.branch (1,0) .done .done)
def c32743 : Cut := ⟨32743,[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-279411967793350),(0,10878787173485113),(2152720621883097,3229080932824645)]⟩
def f32743 : AnnotatedLeaf := [⟨⟨38985973304430105,[0, 2, 5, 12, 1, 6, 10]⟩,.terminal⟩,⟨⟨33071620733497830,[2, 5, 1, 10, 0, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t32743 : CornerProof.Search := (.branch (1,1) .done .done)
def c32964 : Cut := ⟨32964,[(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,14148475504056880),(5439393586742556,10878787173485113),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f32964 : AnnotatedLeaf := [⟨⟨17699538240647239,[0, 2, 3, 1, 5, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨54358055797280696,[0, 7, 3, 1, 4]⟩,.terminal⟩]
def t32964 : CornerProof.Search := (.branch (1,1) .done .done)
def c33103 : Cut := ⟨33103,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-5112711476972357,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-5247256515840051),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f33103 : AnnotatedLeaf := [⟨⟨51832576413580597,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20225017624347338,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t33103 : CornerProof.Search := (.branch (2,1) .done .done)
def c33156 : Cut := ⟨33156,[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33156 : AnnotatedLeaf := [⟨⟨34997224105596693,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨37060369932331242,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33156 : CornerProof.Search := (.branch (1,3) .done .done)
def c33248 : Cut := ⟨33248,[(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33248 : AnnotatedLeaf := [⟨⟨32628817882993103,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39428776154934832,[0, 9, 6, 2, 7, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t33248 : CornerProof.Search := (.branch (1,1) .done .done)
def c33350 : Cut := ⟨33350,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4404364070589282),(-6799241983428197,-5439393586742557),(-2690900777353873,-2152720621883098)]⟩
def f33350 : AnnotatedLeaf := [⟨⟨44036979197496803,[9, 6, 2, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28020614840431132,[9, 2, 7, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33350 : CornerProof.Search := (.branch (1,1) .done .done)
def c33514 : Cut := ⟨33514,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-11558711371827934,-11218749272656524),(-8942120438685638,-8610882487532389),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-3399620991714099,-2719696793371279),(-2152720621883098,-1774602000048772)]⟩
def f33514 : AnnotatedLeaf := [⟨⟨11032965132510771,[0, 9, 6, 2, 1, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨61024628905417164,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.rotate 3 .terminal)⟩]
def t33514 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c32735,c32743,c32964,c33103,c33156,c33248,c33350,c33514]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32735,t32735,c32735.box),(f32743,t32743,c32743.box),(f32964,t32964,c32964.box),(f33103,t33103,c33103.box),(f33156,t33156,c33156.box),(f33248,t33248,c33248.box),(f33350,t33350,c33350.box),(f33514,t33514,c33514.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32735 : FifthStrict.CornerKernel.rawCheck f32735 t32735 c32735.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32735 : StrictCut c32735 := physical c32735 f32735 t32735 check32735
theorem check32743 : FifthStrict.CornerKernel.rawCheck f32743 t32743 c32743.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32743 : StrictCut c32743 := physical c32743 f32743 t32743 check32743
theorem check32964 : FifthStrict.CornerKernel.rawCheck f32964 t32964 c32964.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32964 : StrictCut c32964 := physical c32964 f32964 t32964 check32964
theorem check33103 : FifthStrict.CornerKernel.rawCheck f33103 t33103 c33103.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33103 : StrictCut c33103 := physical c33103 f33103 t33103 check33103
theorem check33156 : FifthStrict.CornerKernel.rawCheck f33156 t33156 c33156.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33156 : StrictCut c33156 := physical c33156 f33156 t33156 check33156
theorem check33248 : FifthStrict.CornerKernel.rawCheck f33248 t33248 c33248.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33248 : StrictCut c33248 := physical c33248 f33248 t33248 check33248
theorem check33350 : FifthStrict.CornerKernel.rawCheck f33350 t33350 c33350.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33350 : StrictCut c33350 := physical c33350 f33350 t33350 check33350
theorem check33514 : FifthStrict.CornerKernel.rawCheck f33514 t33514 c33514.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33514 : StrictCut c33514 := physical c33514 f33514 t33514 check33514
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32735
  · exact area32743
  · exact area32964
  · exact area33103
  · exact area33156
  · exact area33248
  · exact area33350
  · exact area33514
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0029
