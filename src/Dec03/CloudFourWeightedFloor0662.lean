import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0662
def c25833 : Cut := ⟨25833,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25833 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25833 : CornerProof.Search := .done
theorem check25833 : FifthStrict.CornerKernel.rawCheck f25833 t25833 c25833.box = true := by decide +kernel
theorem area25833 : StrictCut c25833 := physical c25833 f25833 t25833 check25833
def c25834 : Cut := ⟨25834,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f25834 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25834 : CornerProof.Search := .done
theorem check25834 : FifthStrict.CornerKernel.rawCheck f25834 t25834 c25834.box = true := by decide +kernel
theorem area25834 : StrictCut c25834 := physical c25834 f25834 t25834 check25834
def c25835 : Cut := ⟨25835,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f25835 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25835 : CornerProof.Search := .done
theorem check25835 : FifthStrict.CornerKernel.rawCheck f25835 t25835 c25835.box = true := by decide +kernel
theorem area25835 : StrictCut c25835 := physical c25835 f25835 t25835 check25835
def c25836 : Cut := ⟨25836,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f25836 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25836 : CornerProof.Search := .done
theorem check25836 : FifthStrict.CornerKernel.rawCheck f25836 t25836 c25836.box = true := by decide +kernel
theorem area25836 : StrictCut c25836 := physical c25836 f25836 t25836 check25836
def c25839 : Cut := ⟨25839,[(73100456770960552,74279496396298625),(345311230270888240,345753370130390018),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25839 : AnnotatedLeaf := [⟨⟨8510812143524245,[2, 7, 1, 11, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20169142148317695,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13123229834761494,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18106105993241272,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12148303918083226,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t25839 : CornerProof.Search := .done
theorem check25839 : FifthStrict.CornerKernel.rawCheck f25839 t25839 c25839.box = true := by decide +kernel
theorem area25839 : StrictCut c25839 := physical c25839 f25839 t25839 check25839
def c25840 : Cut := ⟨25840,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f25840 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25840 : CornerProof.Search := .done
theorem check25840 : FifthStrict.CornerKernel.rawCheck f25840 t25840 c25840.box = true := by decide +kernel
theorem area25840 : StrictCut c25840 := physical c25840 f25840 t25840 check25840
def c25841 : Cut := ⟨25841,[(73100456770960552,74279496396298625),(345311230270888240,345753370130390018),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f25841 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25841 : CornerProof.Search := .done
theorem check25841 : FifthStrict.CornerKernel.rawCheck f25841 t25841 c25841.box = true := by decide +kernel
theorem area25841 : StrictCut c25841 := physical c25841 f25841 t25841 check25841
def c25842 : Cut := ⟨25842,[(73100456770960552,74279496396298625),(345311230270888240,345753370130390018),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25842 : AnnotatedLeaf := [⟨⟨8510812143524245,[2, 7, 1, 11, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20169142148317695,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13123229834761494,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18106105993241272,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12148303918083226,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t25842 : CornerProof.Search := .done
theorem check25842 : FifthStrict.CornerKernel.rawCheck f25842 t25842 c25842.box = true := by decide +kernel
theorem area25842 : StrictCut c25842 := physical c25842 f25842 t25842 check25842
def c25843 : Cut := ⟨25843,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f25843 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t25843 : CornerProof.Search := .done
theorem check25843 : FifthStrict.CornerKernel.rawCheck f25843 t25843 c25843.box = true := by decide +kernel
theorem area25843 : StrictCut c25843 := physical c25843 f25843 t25843 check25843
def c25844 : Cut := ⟨25844,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f25844 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25844 : CornerProof.Search := .done
theorem check25844 : FifthStrict.CornerKernel.rawCheck f25844 t25844 c25844.box = true := by decide +kernel
theorem area25844 : StrictCut c25844 := physical c25844 f25844 t25844 check25844
def c25845 : Cut := ⟨25845,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f25845 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25845 : CornerProof.Search := .done
theorem check25845 : FifthStrict.CornerKernel.rawCheck f25845 t25845 c25845.box = true := by decide +kernel
theorem area25845 : StrictCut c25845 := physical c25845 f25845 t25845 check25845
def c25846 : Cut := ⟨25846,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f25846 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25846 : CornerProof.Search := .done
theorem check25846 : FifthStrict.CornerKernel.rawCheck f25846 t25846 c25846.box = true := by decide +kernel
theorem area25846 : StrictCut c25846 := physical c25846 f25846 t25846 check25846
def c25848 : Cut := ⟨25848,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f25848 : AnnotatedLeaf := [⟨⟨19806332718991148,[0, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1073242666004660,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨31378824751832771,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6328000191985315,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13471193709114039,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t25848 : CornerProof.Search := .done
theorem check25848 : FifthStrict.CornerKernel.rawCheck f25848 t25848 c25848.box = true := by decide +kernel
theorem area25848 : StrictCut c25848 := physical c25848 f25848 t25848 check25848
def c25850 : Cut := ⟨25850,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f25850 : AnnotatedLeaf := [⟨⟨10191438935271761,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26108709040498127,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1748068448368968,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨11951239873159578,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22058137740629499,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25850 : CornerProof.Search := .done
theorem check25850 : FifthStrict.CornerKernel.rawCheck f25850 t25850 c25850.box = true := by decide +kernel
theorem area25850 : StrictCut c25850 := physical c25850 f25850 t25850 check25850
def c25863 : Cut := ⟨25863,[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-7534522176590841,-6458161865649292),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f25863 : AnnotatedLeaf := [⟨⟨2652229985997276,[9, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨2677184467536379,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨58501735394092569,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨6024436104241085,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨2202008086060625,[9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t25863 : CornerProof.Search := .done
theorem check25863 : FifthStrict.CornerKernel.rawCheck f25863 t25863 c25863.box = true := by decide +kernel
theorem area25863 : StrictCut c25863 := physical c25863 f25863 t25863 check25863
def c25887 : Cut := ⟨25887,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f25887 : AnnotatedLeaf := [⟨⟨1159797600517916,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37677988829427625,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1006846277915565,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨13852149828357584,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18360811501709244,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25887 : CornerProof.Search := .done
theorem check25887 : FifthStrict.CornerKernel.rawCheck f25887 t25887 c25887.box = true := by decide +kernel
theorem area25887 : StrictCut c25887 := physical c25887 f25887 t25887 check25887
def c25888 : Cut := ⟨25888,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f25888 : AnnotatedLeaf := [⟨⟨1159797600517916,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37677988829427625,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1006846277915565,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13852149828357584,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18360811501709244,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t25888 : CornerProof.Search := .done
theorem check25888 : FifthStrict.CornerKernel.rawCheck f25888 t25888 c25888.box = true := by decide +kernel
theorem area25888 : StrictCut c25888 := physical c25888 f25888 t25888 check25888
def c25909 : Cut := ⟨25909,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f25909 : AnnotatedLeaf := [⟨⟨13941575694400831,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22626349290136216,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13929082348734042,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨4680783275010238,[0, 9, 6, 2, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16879803429646606,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25909 : CornerProof.Search := .done
theorem check25909 : FifthStrict.CornerKernel.rawCheck f25909 t25909 c25909.box = true := by decide +kernel
theorem area25909 : StrictCut c25909 := physical c25909 f25909 t25909 check25909
def cuts : List Cut := [c25833,c25834,c25835,c25836,c25839,c25840,c25841,c25842,c25843,c25844,c25845,c25846,c25848,c25850,c25863,c25887,c25888,c25909]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25833
  · exact area25834
  · exact area25835
  · exact area25836
  · exact area25839
  · exact area25840
  · exact area25841
  · exact area25842
  · exact area25843
  · exact area25844
  · exact area25845
  · exact area25846
  · exact area25848
  · exact area25850
  · exact area25863
  · exact area25887
  · exact area25888
  · exact area25909
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0662
