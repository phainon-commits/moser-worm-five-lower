import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0532
def c17022 : Cut := ⟨17022,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17022 : AnnotatedLeaf := [⟨⟨40216519716905438,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6168568231875975,[0, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14982322534353875,[0, 9, 2, 10, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨10690183554792646,[0, 9, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t17022 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
def c17035 : Cut := ⟨17035,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f17035 : AnnotatedLeaf := [⟨⟨28710748753172396,[11, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨7346221632138896,[11, 5, 9, 3, 7, 4]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21020794527189262,[0, 2, 5, 9, 1, 7, 10]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14979829125427380,[0, 5, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t17035 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (2,3) .done .done)))
def c17063 : Cut := ⟨17063,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f17063 : AnnotatedLeaf := [⟨⟨4249240639623012,[0, 8, 5, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1903655852030352,[0, 8, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨61798538716628235,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4106158829646335,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17063 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))
def c17196 : Cut := ⟨17196,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9232908138849755),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17196 : AnnotatedLeaf := [⟨⟨23386350390931844,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8818615532763095,[8, 5, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨8443093505954405,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31409534608278590,[8, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t17196 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))
def c17483 : Cut := ⟨17483,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f17483 : AnnotatedLeaf := [⟨⟨27826523243319143,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31049554724951522,[0, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7761835134800481,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5419680934856788,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t17483 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c17494 : Cut := ⟨17494,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-5112711476972357),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f17494 : AnnotatedLeaf := [⟨⟨17805580718049245,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8196880408846273,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11619545437148099,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34435587473884316,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t17494 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c17511 : Cut := ⟨17511,[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(8159090380113834,9518938776799473),(-10763603109415486,-9899915022669358),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f17511 : AnnotatedLeaf := [⟨⟨33012556165483814,[0, 9, 6, 2, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27895730050659878,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1757210036793799,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨9392097784990443,[0, 9, 6, 7, 3, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t17511 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
def c17524 : Cut := ⟨17524,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17524 : AnnotatedLeaf := [⟨⟨24851588868205517,[2, 7, 10, 11, 1, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2053616354038220,[2, 7, 10, 11, 1, 3, 5, 0, 9, 6]⟩,(.cut 1 6 true (.side 10 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13462690061797629,[0, 9, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨31689698753886568,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17524 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def cuts : List Cut := [c17022,c17035,c17063,c17196,c17483,c17494,c17511,c17524]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17022,t17022,c17022.box),(f17035,t17035,c17035.box),(f17063,t17063,c17063.box),(f17196,t17196,c17196.box),(f17483,t17483,c17483.box),(f17494,t17494,c17494.box),(f17511,t17511,c17511.box),(f17524,t17524,c17524.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17022 : FifthStrict.CornerKernel.rawCheck f17022 t17022 c17022.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17022 : StrictCut c17022 := physical c17022 f17022 t17022 check17022
theorem check17035 : FifthStrict.CornerKernel.rawCheck f17035 t17035 c17035.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17035 : StrictCut c17035 := physical c17035 f17035 t17035 check17035
theorem check17063 : FifthStrict.CornerKernel.rawCheck f17063 t17063 c17063.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17063 : StrictCut c17063 := physical c17063 f17063 t17063 check17063
theorem check17196 : FifthStrict.CornerKernel.rawCheck f17196 t17196 c17196.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17196 : StrictCut c17196 := physical c17196 f17196 t17196 check17196
theorem check17483 : FifthStrict.CornerKernel.rawCheck f17483 t17483 c17483.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17483 : StrictCut c17483 := physical c17483 f17483 t17483 check17483
theorem check17494 : FifthStrict.CornerKernel.rawCheck f17494 t17494 c17494.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17494 : StrictCut c17494 := physical c17494 f17494 t17494 check17494
theorem check17511 : FifthStrict.CornerKernel.rawCheck f17511 t17511 c17511.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17511 : StrictCut c17511 := physical c17511 f17511 t17511 check17511
theorem check17524 : FifthStrict.CornerKernel.rawCheck f17524 t17524 c17524.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17524 : StrictCut c17524 := physical c17524 f17524 t17524 check17524
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17022
  · exact area17035
  · exact area17063
  · exact area17196
  · exact area17483
  · exact area17494
  · exact area17511
  · exact area17524
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0532
