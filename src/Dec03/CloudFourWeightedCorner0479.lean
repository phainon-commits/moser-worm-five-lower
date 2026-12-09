import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0479
def c8506 : Cut := ⟨8506,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f8506 : AnnotatedLeaf := [⟨⟨22687425140101226,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨1880632515890167,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨47489536381936541,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t8506 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))
def c8762 : Cut := ⟨8762,[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f8762 : AnnotatedLeaf := [⟨⟨18645910470996850,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12186316532723648,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41225367034207437,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8762 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done))
def c8857 : Cut := ⟨8857,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f8857 : AnnotatedLeaf := [⟨⟨7648220989532157,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨2188087930188792,[9, 6, 2, 7, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨62221285118206985,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.rotate 3 .terminal)⟩]
def t8857 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c8880 : Cut := ⟨8880,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9005639207830070),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8880 : AnnotatedLeaf := [⟨⟨21272355226080636,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35317775194978177,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15467463616869121,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8880 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c9191 : Cut := ⟨9191,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(0,6458161865649291)]⟩
def f9191 : AnnotatedLeaf := [⟨⟨19661324632677631,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40570163585149380,[2, 8, 5, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11826105820100923,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t9191 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) .done .done)))
def c9193 : Cut := ⟨9193,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,14148475504056880),(-10878787173485114,-5439393586742557),(5381801554707742,6458161865649291),(-10878787173485114,-5439393586742557),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]⟩
def f9193 : AnnotatedLeaf := [⟨⟨6847060303551690,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨54612855412966481,[0, 8, 5, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨10597678321409763,[0, 8, 5, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t9193 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c9334 : Cut := ⟨9334,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9334 : AnnotatedLeaf := [⟨⟨24395007741029608,[6, 2, 1, 11, 3, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨18621655812786089,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29040930484112237,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t9334 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done))
def c9412 : Cut := ⟨9412,[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9024773381350902,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9412 : AnnotatedLeaf := [⟨⟨20005260048987761,[8, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16938329959738695,[4, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨35114004029201479,[2, 6, 10, 1, 8, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t9412 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
def cuts : List Cut := [c8506,c8762,c8857,c8880,c9191,c9193,c9334,c9412]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8506,t8506,c8506.box),(f8762,t8762,c8762.box),(f8857,t8857,c8857.box),(f8880,t8880,c8880.box),(f9191,t9191,c9191.box),(f9193,t9193,c9193.box),(f9334,t9334,c9334.box),(f9412,t9412,c9412.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8506 : FifthStrict.CornerKernel.rawCheck f8506 t8506 c8506.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8506 : StrictCut c8506 := physical c8506 f8506 t8506 check8506
theorem check8762 : FifthStrict.CornerKernel.rawCheck f8762 t8762 c8762.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8762 : StrictCut c8762 := physical c8762 f8762 t8762 check8762
theorem check8857 : FifthStrict.CornerKernel.rawCheck f8857 t8857 c8857.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8857 : StrictCut c8857 := physical c8857 f8857 t8857 check8857
theorem check8880 : FifthStrict.CornerKernel.rawCheck f8880 t8880 c8880.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8880 : StrictCut c8880 := physical c8880 f8880 t8880 check8880
theorem check9191 : FifthStrict.CornerKernel.rawCheck f9191 t9191 c9191.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9191 : StrictCut c9191 := physical c9191 f9191 t9191 check9191
theorem check9193 : FifthStrict.CornerKernel.rawCheck f9193 t9193 c9193.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9193 : StrictCut c9193 := physical c9193 f9193 t9193 check9193
theorem check9334 : FifthStrict.CornerKernel.rawCheck f9334 t9334 c9334.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9334 : StrictCut c9334 := physical c9334 f9334 t9334 check9334
theorem check9412 : FifthStrict.CornerKernel.rawCheck f9412 t9412 c9412.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9412 : StrictCut c9412 := physical c9412 f9412 t9412 check9412
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8506
  · exact area8762
  · exact area8857
  · exact area8880
  · exact area9191
  · exact area9193
  · exact area9334
  · exact area9412
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0479
