export const problemStatuses = [
  "needs_statement",
  "statement_review",
  "open",
  "claimed",
  "verifying",
  "solved",
  "known_missing_proof",
  "disputed",
  "archived",
] as const;

export type ProblemStatus = (typeof problemStatuses)[number];

export interface ProblemSummary {
  id: string;
  title: string;
  field: string;
  status: ProblemStatus;
  difficulty: number | null;
  leanReady: boolean;
  prizeUsd?: number;
}
